module

public import RotaRectangular.Packing.Schur

/-! Adding deterministic drift errors in Euclidean operator norm. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound

namespace RotaPacking.Norm

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {A B : Matrix X Y ℝ} {a b : ℝ}

theorem bilinear (w z : X → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : w ⬝ᵥ w ≤ a^2) (v : z ⬝ᵥ z ≤ b^2) : w ⬝ᵥ z ≤ a*b := by
  have sq : (w ⬝ᵥ z)^2 ≤ (w ⬝ᵥ w) * (z ⬝ᵥ z) := by
    simpa [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ w z
  have le := sq.trans (mul_le_mul u v (dot_nn _) (sq_nonneg _))
  rw [← mul_pow] at le
  exact le_of_sq_le_sq le (mul_nonneg ha hb)

theorem triangle (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : controls A (a^2)) (v : controls B (b^2)) : controls (A+B) ((a+b)^2) := by
  intro w
  let r := Real.sqrt (w ⬝ᵥ w)
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  have eq : r^2 = w ⬝ᵥ w := Real.sq_sqrt (dot_nn _)
  have cross : (A *ᵥ w) ⬝ᵥ (B *ᵥ w) ≤ a*b*(w ⬝ᵥ w) := by
    have bd := bilinear (A *ᵥ w) (B *ᵥ w) (mul_nonneg ha rn) (mul_nonneg hb rn)
      (by rw [mul_pow,eq]; exact u w) (by rw [mul_pow,eq]; exact v w)
    exact bd.trans_eq (by rw [← eq]; ring)
  rw [add_mulVec,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (B *ᵥ w) (A *ᵥ w)]
  linarith [u w,v w]

theorem series {I : Type*} (S : Finset I) (D : I → Matrix X Y ℝ) (c : I → ℝ)
    (n : ∀ i ∈ S, 0 ≤ c i) (le : ∀ i ∈ S, controls (D i) ((c i)^2)) :
    controls (∑ i ∈ S, D i) ((∑ i ∈ S, c i)^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero (sq_nonneg _)
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have sub := subset_insert i S
    exact triangle (n i (mem_insert_self ..)) (sum_nonneg fun j hj => n j (sub hj))
      (le i (mem_insert_self ..)) (ih (fun j hj => n j (sub hj)) (fun j hj => le j (sub hj)))

end RotaPacking.Norm
