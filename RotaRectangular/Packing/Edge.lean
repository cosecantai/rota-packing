module

public import RotaRectangular.Packing.Odds
public import RotaRectangular.Packing.Mixing

/-! Relative edge odds with a finite error. The switch has d+2
edges, and up to f left vertices may be frozen. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {x : E} {y : Y} {τ : E → Y} {F : Finset E}
  {f : (E ≃ Y) → ℝ} {d h l : ℕ} {a b B J ε η : ℝ}

structure Band (B J η : ℝ) (l d : ℕ) : Prop where
  nn : 0 ≤ η
  small : η ≤ 1/2
  mixing : ∃ h : ℕ, 0 < h ∧ 2 * h ≤ d+1 ∧ (1/2 : ℝ)^h + loss B J l (d+1) ≤ η * J

theorem loss_nonneg (b : 0 ≤ B) (j : 0 ≤ J) (l d : ℕ) : 0 ≤ loss B J l d := by
  unfold loss
  positivity

theorem loss_mono (b : 0 ≤ B) (j : 0 ≤ J) {l' d' : ℕ}
    (le : l' ≤ l) (de : d' ≤ d) : loss B J l' d' ≤ loss B J l d := by
  unfold loss
  have left := Nat.cast_le (α := ℝ) |>.mpr le
  have right := Nat.cast_le (α := ℝ) |>.mpr de
  gcongr

omit [DecidableEq Y] in
theorem Regular.band (r : Regular P B J) (t : Band B J η l d)
    (size : F.card ≤ l) {k : ℕ} (lo : d ≤ k) (hi : k ≤ d+1)
    (M : E ≃ Y) (x z : E) :
    J * (1 - η) ≤ simpleCost (directed P M) F k x z ∧
      simpleCost (directed P M) F k x z ≤ J * (1 + η) := by
  obtain ⟨h,pos,long,err⟩ := t.mixing
  have up : (1/2 : ℝ)^h ≤ J := by
    linarith [loss_nonneg r.bound r.mass.le l (d+1),
      mul_le_mul_of_nonneg_right t.small r.mass.le,r.mass]
  have mix := r.mixed M pos le_rfl up
  have old := mix.simple_bounds (d := k) (by omega) F x z
  have le := loss_mono r.bound r.mass.le size hi
  constructor <;> linarith [loss_nonneg r.bound r.mass.le l (d+1)]

theorem ratio_lower {u v : ℝ} (pos : 0 < J) (nn : 0 ≤ η) (hu : 0 ≤ u)
    (h : J * (1 - η) * u ≤ J * (1 + η) * v) : (1 - 2*η) * u ≤ v := by
  apply le_of_mul_le_mul_left _ (mul_pos pos (show 0 < 1 + η by linarith))
  calc
    _ ≤ J * (1 - η) * u := by
      linarith [mul_nonneg pos.le (mul_nonneg (sq_nonneg η) hu)]
    _ ≤ _ := h

theorem ratio_upper {u v : ℝ} (pos : 0 < J) (nn : 0 ≤ η) (small : η ≤ 1/2)
    (hv : 0 ≤ v) (h : J * (1 - η) * u ≤ J * (1 + η) * v) : u ≤ (1 + 4*η) * v := by
  apply le_of_mul_le_mul_left _ (mul_pos pos (show 0 < 1 - η by linarith))
  refine h.trans ?_
  linarith [mul_nonneg pos.le (mul_nonneg nn (mul_nonneg (show 0 ≤ 1 - 2*η by linarith) hv))]

theorem edge_odds (r : Regular P B J) (t : Band B J η l d)
    (size : F.card ≤ l) (free : x ∉ F) (outside : ∀ i ∈ F, τ i ≠ y)
    (pos : ∀ M, 0 ≤ f M) (na : 0 ≤ a) (nb : 0 ≤ b) (tilt : Tilt F τ x y d f a b) :
    (1 - 2*η) * (a * P x y * part P f (absent F τ x y)) ≤ part P f (present F τ x y) ∧
    part P f (present F τ x y) ≤ (1 + 4*η) * (b * P x y * part P f (absent F τ x y)) := by
  have eq := odds r.nn pos free outside na nb tilt
    (fun M => r.band t size (Nat.le_succ _) le_rfl M x x)
    (fun M => r.band t size le_rfl (Nat.le_succ _) M (M.symm y) x)
  have miss := part_nn r.nn pos (absent F τ x y)
  have p := r.nn x y
  refine ⟨ratio_lower r.mass t.nn (by positivity) ?_,ratio_upper r.mass t.nn t.small
    (by positivity) ?_⟩ <;> linarith [eq.1,eq.2]

theorem split_part (P : Matrix E Y ℝ) (f : (E ≃ Y) → ℝ)
    (F : Finset E) (τ : E → Y) (x : E) (y : Y) :
    part P f (Frozen F τ) = part P f (present F τ x y) + part P f (absent F τ x y) := by
  unfold part
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro M _
  by_cases eq : M x = y <;> simp [present,absent,eq]

theorem relative {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (bd : p ≤ B)
    (nn : 0 ≤ η) (small : η ≤ 1/2)
    (lo : (1 - 2*η) * (p * v) ≤ u) (hi : u ≤ (1 + 4*η) * (p * v)) :
    |u - p * (u + v)| ≤ (4*η + 3*B) * (p * (u + v)) := by
  have bn := hp.trans bd
  have pv := mul_nonneg hp hv
  have pu := mul_nonneg hp hu
  have ub : u ≤ 3 * (p * v) := by linarith [mul_le_mul_of_nonneg_right small pv]
  have pc : p * u ≤ 3 * B * (p * v) := by
    linarith [mul_le_mul_of_nonneg_left ub hp,mul_le_mul_of_nonneg_right bd pv]
  rw [abs_le]
  constructor <;> linarith [mul_nonneg nn pv,mul_nonneg nn pu,mul_nonneg bn pv,mul_nonneg bn pu]

/-- Marginal error for a single unfrozen edge in the unmodified law,
with the partition function of the frozen event left on both sides. -/
theorem edge_marginal (r : Regular P B J) (t : Band B J η l d)
    (size : F.card ≤ l) (free : x ∉ F) (outside : ∀ i ∈ F, τ i ≠ y) :
    |part P (fun _ => 1) (present F τ x y) -
      P x y * part P (fun _ => 1) (Frozen F τ)| ≤
      (4*η + 3*B) * (P x y * part P (fun _ => 1) (Frozen F τ)) := by
  have neutral : Tilt F τ x y d (fun _ => 1) 1 1 := by intro M p _; simp
  have pair := edge_odds r t size free outside (fun _ => zero_le_one) zero_le_one zero_le_one neutral
  simp only [one_mul] at pair
  rw [split_part _ _ F τ x y]
  exact relative (part_nn r.nn (fun _ => zero_le_one) _)
    (part_nn r.nn (fun _ => zero_le_one) _) (r.nn x y) (r.entry x y)
    t.nn t.small pair.1 pair.2

end RotaPacking.Walk
