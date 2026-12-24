module

public import RotaRectangular.Packing.Restrictions
public import RotaRectangular.Packing.Kernel

/-! A weighted Schur estimate. In the random version, it suffices to
bound the expected row sums of the Gram matrix of a nonnegative envelope.
This avoids choosing a test vector depending on the next draw. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound

namespace RotaPacking.Norm

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
  {P : Law Ω} {A B : Matrix X Y ℝ} {u v h γ : ℝ}

def budget (B : Matrix X Y ℝ) (y : Y) :=
  ∑ x, (∑ z, B x z) * B x y

theorem envelope (le : ∀ x y, |A x y| ≤ B x y) (w : Y → ℝ) :
    (A *ᵥ w) ⬝ᵥ (A *ᵥ w) ≤ ∑ y, budget B y * (w y * w y) := by
  have nn (x : X) (y : Y) := (abs_nonneg _).trans (le x y)
  have each (x : X) :
      (A *ᵥ w) x * (A *ᵥ w) x ≤ (∑ z, B x z) * ∑ y, B x y * (w y * w y) := by
    rw [← sq]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun y _ => nn x y)
      (fun y _ => mul_nonneg (nn x y) (mul_self_nonneg _))
    intro y _
    rw [mul_pow,← mul_assoc,← sq,← sq]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (le x y) 2
  refine (sum_le_sum (fun x _ => each x)).trans_eq ?_
  simp_rw [mul_sum,← mul_assoc,budget,sum_mul]
  exact sum_comm

theorem limit (le : ∀ x y, |A x y| ≤ B x y) (h : ∀ y, budget B y ≤ γ) :
    controls A γ := by
  intro w
  refine (envelope le w).trans ?_
  rw [dotProduct,mul_sum]
  exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (h y) (mul_self_nonneg _))

theorem schur (le : ∀ x y, |A x y| ≤ B x y)
    (row : ∀ x, ∑ y, B x y ≤ u) (col : ∀ y, ∑ x, B x y ≤ v) (nu : 0 ≤ u) :
    controls A (u*v) := by
  apply limit le
  intro y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (col y) nu)
  rw [mul_sum]
  exact sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_right (row x) ((abs_nonneg _).trans (le x y)))

theorem scaled (le : ∀ x y, |A x y| ≤ h * B x y)
    (row : ∀ x, ∑ y, B x y ≤ u) (col : ∀ y, ∑ x, B x y ≤ v)
    (nh : 0 ≤ h) (nu : 0 ≤ u) : controls A (h^2*(u*v)) := by
  rw [show h^2*(u*v) = h*u*(h*v) by ring]
  refine schur (B:=of fun x y => h * B x y) le ?_ ?_ (mul_nonneg nh nu)
  · intro x; simp only [of_apply,← mul_sum]; exact mul_le_mul_of_nonneg_left (row x) nh
  · intro y; simp only [of_apply,← mul_sum]; exact mul_le_mul_of_nonneg_left (col y) nh

def second (P : Law Ω) (D : Ω → Matrix X Y ℝ) (γ : ℝ) :=
  ∀ w : Y → ℝ, P.mean (fun a => (D a *ᵥ w) ⬝ᵥ (D a *ᵥ w)) ≤ γ * (w ⬝ᵥ w)

theorem expected {D F : Ω → Matrix X Y ℝ}
    (le : ∀ a, P.w a ≠ 0 → ∀ x y, |D a x y| ≤ F a x y)
    (h : ∀ y, P.mean (fun a => budget (F a) y) ≤ γ) : second P D γ := by
  intro w
  refine (P.mean_le (fun a ha => envelope (le a ha) w)).trans ?_
  rw [Law.mean_sum,dotProduct,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [Law.mean_mul]
  exact mul_le_mul_of_nonneg_right (h y) (mul_self_nonneg _)

theorem grow (bound : controls A u) (h : u ≤ v) : controls A v :=
  fun w => (bound w).trans (mul_le_mul_of_nonneg_right h (dot_nn _))

theorem zero (nu : 0 ≤ u) : controls (0 : Matrix X Y ℝ) u := by
  intro w; rw [zero_mulVec,zero_dotProduct]; exact mul_nonneg nu (dot_nn _)

theorem pair (w z : X → ℝ) :
    (w + z) ⬝ᵥ (w + z) ≤ 2*(w ⬝ᵥ w + z ⬝ᵥ z) := by
  simp only [dotProduct,Pi.add_apply,← sum_add_distrib,mul_sum]
  exact sum_le_sum (fun i _ => by nlinarith [sq_nonneg (w i-z i)])

theorem add (a : controls A u) (b : controls B v) : controls (A+B) (2*(u+v)) := by
  intro w
  rw [add_mulVec]
  exact (pair _ _).trans (by linarith [a w,b w])

theorem minus (a : controls A u) : controls (-A) u := by
  intro w
  simpa [neg_mulVec] using a w

theorem sub (a : controls A u) (b : controls B v) : controls (A-B) (2*(u+v)) := by
  rw [sub_eq_add_neg]; exact add a (minus b)

end RotaPacking.Norm
