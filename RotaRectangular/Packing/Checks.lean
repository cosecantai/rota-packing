module

public import RotaRectangular.Packing.RowChoice

/-! Numerical checks on the unmarked lists. The slack parameter k is
q minus the active fraction, where q is the probability of being allowed. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Walk RotaRectangular.TraceBound

namespace RotaPacking.Main

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  {L : X → Finset Y} {U : Finset Y} {B γ q k : ℝ}

structure Balanced (L : X → Finset Y) (q k B γ : ℝ) : Prop where
  low : 3/4 ≤ q
  up : q ≤ 1
  gap : 0 < k
  order : 0 < Fintype.card Y
  mass : k = q - (Fintype.card X:ℝ) / Fintype.card Y
  big : 4 / (Fintype.card Y:ℝ) ≤ B
  live : ∀ x, (L x).Nonempty
  short : ∀ x, ((L x).card:ℝ)⁻¹ ≤ B/2
  load : ∀ y, |(∑ x, weights L x y) - (Fintype.card X:ℝ) / Fintype.card Y| ≤ k/8
  norm : controls (weights L - flat X Y (Fintype.card Y:ℝ)⁻¹) γ
  pn : 0 ≤ γ
  small : 32 * γ ≤ k

structure Pass (L : X → Finset Y) (q k : ℝ) (U : Finset Y) : Prop where
  total : |(U.card:ℝ) - Fintype.card Y * q| ≤ k/4 * Fintype.card Y
  count : ∀ x, |hits (L x) U - (L x).card * q| ≤ k/100 * (L x).card

namespace Balanced

variable (r : Balanced L q k B γ)
include r

omit [DecidableEq Y] in
theorem gap_le : k ≤ 1 := by
  rw [r.mass]
  exact (sub_le_self _ (by positivity)).trans r.up

omit [DecidableEq Y] in
theorem base_le (y : Y) : (∑ x, weights L x y) ≤ 1 := by
  linarith [(abs_le.mp (r.load y)).2,r.mass,r.up,r.gap]

theorem dummy_room (ok : Pass L q k U) :
    Fintype.card X < U.card ∧ 3/4 * k * Fintype.card Y ≤ (padding X U:ℝ) := by
  have pos : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast r.order
  have num : k * Fintype.card Y = q * Fintype.card Y - Fintype.card X := by
    rw [r.mass,sub_mul,div_mul_cancel₀ _ pos.ne']
  have le : 3/4 * k * Fintype.card Y ≤ (U.card:ℝ) - Fintype.card X := by
    linarith [(abs_le.mp ok.total).1]
  have lt : Fintype.card X < U.card :=
    Nat.cast_lt (α:=ℝ) |>.mp (sub_pos.mp (lt_of_lt_of_le
      (mul_pos (mul_pos (by norm_num) r.gap) pos) le))
  exact ⟨lt,by rwa [padding,Nat.cast_sub lt.le]⟩

theorem retained (ok : Pass L q k U) (x : X) :
    0 < hits (L x) U ∧ ((L x).card:ℝ) ≤ 2 * hits (L x) U := by
  have lo := (abs_le.mp (ok.count x)).1
  have pos : 0 < ((L x).card:ℝ) := by exact_mod_cast card_pos.mpr (r.live x)
  have a := mul_le_mul_of_nonneg_right r.gap_le pos.le
  have b := mul_le_mul_of_nonneg_right r.low pos.le
  constructor <;> linarith

theorem ratio (ok : Pass L q k U) (x : X) :
    |q * ((L x).card / hits (L x) U) - 1| ≤ k/10 := by
  have e := r.retained ok x
  rw [← mul_div_assoc,div_sub_one e.1.ne',abs_div,abs_of_pos e.1,div_le_iff₀ e.1,
    abs_sub_comm,mul_comm q]
  exact (ok.count x).trans (by linarith [mul_le_mul_of_nonneg_left e.2 r.gap.le,mul_pos r.gap e.1])

theorem rescaled (ok : Pass L q k U) (y : ↥U) :
    |q * (∑ x, active L U x y) - (∑ x, weights L x y.val)| ≤ k/10 := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have nn : 0 ≤ k/10 := by linarith [r.gap]
  refine le_trans ?_ (mul_le_of_le_one_right nn (r.base_le y))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have wn : 0 ≤ weights L x y.val := mul_nonneg (bit_nn _) (by positivity)
  rw [active_scale L U x y (r.live x),← mul_assoc,← sub_one_mul,abs_mul,abs_of_nonneg wn]
  exact mul_le_mul_of_nonneg_right (r.ratio ok x) wn

theorem slack_range (ok : Pass L q k U) (y : ↥U) :
    k/2 ≤ slack (active L U) y ∧ slack (active L U) y ≤ 2*k := by
  have a := abs_le.mp (r.rescaled ok y)
  have b := abs_le.mp (r.load y.val)
  have ge : 3*k/4 ≤ q * slack (active L U) y := by
    unfold slack
    linarith [a.2,b.2,r.mass,r.gap]
  have le : q * slack (active L U) y ≤ 5*k/4 := by
    unfold slack
    linarith [a.1,b.1,r.mass,r.gap]
  have qp : 0 < q := by linarith [r.low]
  constructor
  · apply le_of_mul_le_mul_left _ qp
    linarith [mul_le_mul_of_nonneg_right r.up r.gap.le,r.gap]
  · apply le_of_mul_le_mul_left _ qp
    linarith [mul_le_mul_of_nonneg_right r.low r.gap.le,r.gap]

theorem regular (ok : Pass L q k U) :
    Regular (full L U (padding X U)) B (U.card:ℝ)⁻¹ := by
  obtain ⟨lt,delta⟩ := r.dummy_room ok
  have pos : 0 < padding X U := Nat.sub_pos_of_lt lt
  have live (x : X) := (r.retained ok x).1
  have enough (x : X) := (r.retained ok x).2
  have kp := r.gap
  have np : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast r.order
  unfold padding at pos delta
  apply full_regular Function.injective_id (fun _ => rfl) r.norm r.pn live enough
    (Nat.add_sub_of_le lt.le) pos
  · have order : (U.card:ℝ) ≤ Fintype.card Y := Nat.cast_le.mpr (card_le_univ _)
    linarith [mul_le_mul_of_nonneg_right order r.pn,
      mul_le_mul_of_nonneg_right r.small np.le,mul_pos kp np]
  · exact fun y => (by positivity : 0 ≤ k/2).trans (r.slack_range ok y).1
  · intro x
    have p : 0 < ((L x).card:ℝ) := by exact_mod_cast card_pos.mpr (r.live x)
    have e : (hits (L x) U)⁻¹ ≤ 2 * ((L x).card:ℝ)⁻¹ := by
      have hp := live x
      field_simp
      simpa [mul_comm] using enough x
    linarith [r.short x]
  · intro y
    refine le_trans ?_ r.big
    rw [div_le_div_iff₀ (by positivity) np]
    linarith [mul_le_mul_of_nonneg_right (r.slack_range ok y).2 np.le,mul_pos kp np]
  · exact le_trans (by positivity) r.big

end Balanced
end RotaPacking.Main
