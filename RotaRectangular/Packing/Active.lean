module

public import RotaRectangular.Packing.Restrictions
public import RotaRectangular.Packing.SampleTail

/-! The matching matrix in Section 5.2. Active rows are normalized on
the allowed tokens and the remaining mass is divided among dummy rows. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound RotaPacking.Walk

namespace RotaPacking.Main

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq Y]
  {L : X → Finset Y} {V : I → Finset Y} {U : Finset Y}
  {B J γ : ℝ} {d : ℕ}

def weights (L : X → Finset Y) : Matrix X Y ℝ :=
  Matrix.of fun x y => bit (y ∈ L x) * ((L x).card:ℝ)⁻¹

def active (L : X → Finset Y) (U : Finset Y) : Matrix X ↥U ℝ :=
  Matrix.of fun x y => bit (y.val ∈ L x) * (hits (L x) U)⁻¹

def full (L : X → Finset Y) (U : Finset Y) (d : ℕ) := complete (active L U) d

omit [Fintype X] [Fintype Y] in
theorem active_row (live : ∀ x, 0 < hits (L x) U) (x : X) :
    ∑ y, active L U x y = 1 := by
  have eq : ∑ y : ↥U, bit (y.val ∈ L x) = hits (L x) U := by
    rw [show (univ : Finset ↥U) = U.attach from rfl,sum_attach U (fun y => bit (y ∈ L x)),
      bit_sum,inter_comm,hits]
  simp only [active,of_apply,← sum_mul,eq,mul_inv_cancel₀ (live x).ne']

omit [Fintype X] [Fintype Y] in
theorem active_bounds (live : ∀ x, 0 < hits (L x) U) (x : X) (y : ↥U) :
    0 ≤ active L U x y ∧ active L U x y ≤ (hits (L x) U)⁻¹ := by
  have nn := inv_nonneg.mpr (live x).le
  by_cases h : y.val ∈ L x <;> simp [active,h,nn]

omit [Fintype X] [Fintype Y] in
theorem active_eq {x : X} {y : ↥U} (h : y.val ∈ L x) :
    active L U x y = (hits (L x) U)⁻¹ := by simp [active,h]

omit [Fintype X] [Fintype Y] in
theorem active_has {x : X} {y : ↥U} (h : active L U x y ≠ 0) : y.val ∈ L x := by
  by_contra bad
  simp [active,bad] at h

omit [Fintype X] in
theorem hit_total (L : X → Finset Y) (x : X) :
    hits (L x) univ = ((L x).card : ℝ) := by simp [hits]

omit [Fintype X] [Fintype Y] in
theorem active_scale (L : X → Finset Y) (U : Finset Y) (x : X) (y : ↥U)
    (pos : (L x).Nonempty) : active L U x y =
      ((L x).card / hits (L x) U) * weights L x y.val := by
  have np : ((L x).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr pos).ne'
  simp only [active,weights,of_apply,div_eq_mul_inv]
  field_simp

theorem active_norm {f : X → I} (inj : Function.Injective f)
    (lists : ∀ x, L x = V (f x))
    (norm : controls (weights V - flat I Y J) γ) (nn : 0 ≤ γ)
    (live : ∀ x, 0 < hits (L x) U)
    (enough : ∀ x, ((L x).card:ℝ) ≤ 2 * hits (L x) U) :
    centeredBound (active L U) (4*γ) := by
  let scale (x : X) := (L x).card / hits (L x) U
  have control (x : X) : (scale x)^2 ≤ 4 := by
    have le : scale x ≤ 2 := (div_le_iff₀ (live x)).mpr (enough x)
    have ge : 0 ≤ scale x := div_nonneg (Nat.cast_nonneg _) (live x).le
    nlinarith
  refine Norm.centered_restrict norm nn inj (Subtype.val_injective (p := (· ∈ U))) control
    (by norm_num) ?_
  intro x y
  have pos : (L x).Nonempty := by
    have p : 0 < ((L x ∩ U).card : ℝ) := live x
    exact card_pos.mp ((Nat.cast_pos.mp p).trans_le (card_le_card inter_subset_left))
  rw [active_scale L U x y pos]
  simp [scale,weights,lists]

theorem full_regular {f : X → I} (inj : Function.Injective f)
    (lists : ∀ x, L x = V (f x))
    (norm : controls (weights V - flat I Y J) γ) (nn : 0 ≤ γ)
    (live : ∀ x, 0 < hits (L x) U)
    (enough : ∀ x, ((L x).card:ℝ) ≤ 2 * hits (L x) U)
    (size : Fintype.card X + d = U.card) (pos : 0 < d)
    (small : 16 * U.card * γ ≤ d)
    (free : ∀ y, 0 ≤ slack (active L U) y)
    (cap : ∀ x, (hits (L x) U)⁻¹ ≤ B) (dummy : ∀ y, slack (active L U) y / d ≤ B)
    (bn : 0 ≤ B) :
    Regular (full L U d) B ((U.card:ℝ)⁻¹) := by
  rw [← Fintype.card_coe U]
  apply complete_regular (active_row live) (fun x y => (active_bounds live x y).1) free
    (by simpa using size) pos (active_norm inj lists norm nn live enough)
    _ (fun x y => (active_bounds live x y).2.trans (cap _)) dummy bn
  rw [← size,Nat.cast_add] at small
  linarith

end RotaPacking.Main
