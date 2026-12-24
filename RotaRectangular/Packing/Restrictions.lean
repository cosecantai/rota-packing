module

public import RotaRectangular.Packing.Dummies

/-! Operator control is inherited by rectangular restrictions. For the
completed matching matrix, row rescaling is needed only on zero-sum inputs. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound

namespace RotaPacking.Norm

variable {X Y U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  {A : Matrix X Y ℝ} {γ b : ℝ}

theorem transpose (bound : controls A γ) (nn : 0 ≤ γ) : controls Aᵀ γ := by
  intro v
  let w := Aᵀ *ᵥ v
  have eq : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec,← mulVec_transpose]
  have cs : (w ⬝ᵥ w)^2 ≤ (v ⬝ᵥ v) * ((A *ᵥ w) ⬝ᵥ (A *ᵥ w)) := by
    rw [← eq]
    simpa [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ v (A *ᵥ w)
  have up := cs.trans (mul_le_mul_of_nonneg_left (bound w) (dot_nn v))
  by_cases z : w = 0
  · change w ⬝ᵥ w ≤ _
    rw [z,zero_dotProduct]
    exact mul_nonneg nn (dot_nn v)
  apply le_of_mul_le_mul_right _ (dot_pos w z)
  change (w ⬝ᵥ w) * (w ⬝ᵥ w) ≤ _
  exact (le_of_eq (sq _).symm).trans (up.trans_eq (by ring))

theorem rows (bound : controls A γ) {f : U → X} (inj : Function.Injective f) :
    controls (A.submatrix f id) γ := by
  classical
  intro v
  refine le_trans ?_ (bound v)
  let w := A *ᵥ v
  change ∑ i, w (f i) * w (f i) ≤ ∑ x, w x * w x
  rw [← sum_image inj.injOn (f:=fun x => w x * w x)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_self_nonneg _)

theorem restrict (bound : controls A γ) (nn : 0 ≤ γ)
    {f : U → X} {g : V → Y} (left : Function.Injective f) (right : Function.Injective g) :
    controls (A.submatrix f g) γ := by
  have h := transpose (rows (transpose (rows bound left) nn) right) nn
  exact h

theorem rescale (bound : controls A γ) {C : Matrix X Y ℝ}
    {scale : X → ℝ} (mag : ∀ x, (scale x)^2 ≤ b) (nn : 0 ≤ b)
    (eq : ∀ x y, C x y = scale x * A x y) :
    controls C (b * γ) := by
  intro v
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound v) nn)
  have same (x : X) : (C *ᵥ v) x = scale x * (A *ᵥ v) x := by
    simp only [mulVec,dotProduct,eq,mul_sum,mul_assoc]
  unfold dotProduct
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [same,← sq,← sq,mul_pow]
  exact mul_le_mul_of_nonneg_right (mag x) (sq_nonneg _)

open RotaPacking.Walk

theorem centered_restrict {J : ℝ} (bound : controls (A - flat X Y J) γ) (nn : 0 ≤ γ)
    {f : U → X} {g : V → Y} (left : Function.Injective f) (right : Function.Injective g)
    {C : Matrix U V ℝ} {scale : U → ℝ} (mag : ∀ x, (scale x)^2 ≤ b) (bn : 0 ≤ b)
    (eq : ∀ x y, C x y = scale x * A (f x) (g y)) : centeredBound C (b*γ) := by
  let M := (A - flat X Y J).submatrix f g
  let D := Matrix.of fun x y => scale x * M x y
  have bd : controls D (b*γ) := rescale (restrict bound nn left right) mag bn (fun _ _ => rfl)
  intro v zero
  have same : C *ᵥ v = D *ᵥ v := by
    funext x
    change (∑ y, C x y * v y) = ∑ y, scale x * (A (f x) (g y) - J) * v y
    simp only [eq,mul_sub,sub_mul,sum_sub_distrib,← mul_sum,zero,mul_zero,sub_zero]
  rw [same]
  exact bd v

end RotaPacking.Norm
