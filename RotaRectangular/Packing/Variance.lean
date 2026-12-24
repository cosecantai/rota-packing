module

public import RotaRectangular.Packing.Schur

/-! A second moment estimate for the sparse deletion matrix. The
off-diagonal bound is required only for a pair in the same row, then
applied to each orientation of the matrix. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound

namespace RotaPacking.Norm

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
  {P : Law Ω} {V : Matrix X Y ℝ} {F D : Ω → Matrix X Y ℝ} {h u : ℝ}

structure Moments (P : Law Ω) (V : Matrix X Y ℝ) (F : Ω → Matrix X Y ℝ) : Prop where
  base : ∀ x y, 0 ≤ V x y
  binary : ∀ a x y, F a x y * F a x y = F a x y
  one : ∀ x y, P.mean (fun a => F a x y) ≤ 60 * V x y
  two : ∀ x y z, z ≠ y →
    P.mean (fun a => F a x z * F a x y) ≤ 3600 * V x z * V x y

namespace Moments

variable (m : Moments P V F)

def cover (h : ℝ) (V : Matrix X Y ℝ) (F : Ω → Matrix X Y ℝ) (a : Ω) :=
  of fun x y => h * (V x y + F a x y)

include m

omit [Fintype X] [Fintype Y] in
theorem product [DecidableEq Y] (h : ℝ) (x : X) (y z : Y) :
    P.mean (fun a => cover h V F a x z * cover h V F a x y) ≤
      h^2 * (3721 * V x z * V x y + if z = y then 60 * V x y else 0) := by
  have pair : P.mean (fun a => F a x z * F a x y) ≤
      3600 * V x z * V x y + if z = y then 60 * V x y else 0 := by
    by_cases eq : z = y
    · subst z
      simp only [m.binary,ite_true]
      exact (m.one x y).trans (le_add_of_nonneg_left (by nlinarith [sq_nonneg (V x y)]))
    · simpa [eq] using m.two x y z eq
  have ex (a : Ω) : cover h V F a x z * cover h V F a x y =
      h^2 * (V x z * V x y + V x z * F a x y + F a x z * V x y + F a x z * F a x y) := by
    simp only [cover,of_apply]; ring
  simp_rw [ex]
  rw [Law.mean_scale,Law.mean_add,Law.mean_add,Law.mean_add,Law.mean_const,
    Law.mean_scale,Law.mean_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (m.one x y) (m.base x z),
    mul_le_mul_of_nonneg_right (m.one x z) (m.base x y)]

omit [Fintype X] in
theorem product_sum (h : ℝ) (row : ∀ x, ∑ y, V x y ≤ 2) (x : X) (y : Y) :
    P.mean (fun a => (∑ z, cover h V F a x z) * cover h V F a x y) ≤
      h^2 * (7502 * V x y) := by
  classical
  simp_rw [sum_mul]
  rw [Law.mean_sum]
  refine (sum_le_sum (fun z _ => m.product h x y z)).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right (row x) (m.base x y)]

theorem variance (bound : ∀ a, P.w a ≠ 0 → ∀ x y, |D a x y| ≤ h * (V x y + F a x y))
    (row : ∀ x, ∑ y, V x y ≤ 2) (col : ∀ y, ∑ x, V x y ≤ u) :
    second P D (h^2 * (7502 * u)) := by
  apply expected (F:=cover h V F) bound
  intro y
  rw [show (fun a => budget (cover h V F a) y) =
      (fun a => ∑ x, (∑ z, cover h V F a x z) * cover h V F a x y) from rfl,
    Law.mean_sum]
  refine (sum_le_sum (fun x _ => m.product_sum h row x y)).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith [col y]) (sq_nonneg _)

end Moments

def average (P : Law Ω) (D : Ω → Matrix X Y ℝ) := of fun x y => P.mean (fun a => D a x y)

omit [Fintype X] in
theorem average_vec (P : Law Ω) (D : Ω → Matrix X Y ℝ) (v : Y → ℝ) (x : X) :
    (average P D *ᵥ v) x = P.mean (fun a => (D a *ᵥ v) x) := by
  simp only [mulVec,dotProduct,average,of_apply,Law.mean_sum,Law.mean_mul]

theorem center (P : Law Ω) (D : Ω → Matrix X Y ℝ) (v : Y → ℝ) (w : X → ℝ) :
    P.mean (fun a => w ⬝ᵥ ((D a - average P D) *ᵥ v)) = 0 := by
  simp_rw [sub_mulVec,dotProduct_sub]
  rw [Law.mean_sub,Law.mean_const]
  simp only [dotProduct,Law.mean_sum,Law.mean_scale,average_vec]
  rw [sub_self]

theorem centered (bd : second P D u) : second P (fun a => D a - average P D) u := by
  intro w
  refine le_trans ?_ (bd w)
  simp only [sub_mulVec,dotProduct,Pi.sub_apply,Law.mean_sum]
  refine sum_le_sum fun x _ => ?_
  let f (a : Ω) := (D a *ᵥ w) x
  rw [average_vec]
  have eq (a : Ω) : (f a - P.mean f) * (f a - P.mean f) =
      f a * f a - 2 * P.mean f * f a + (P.mean f)^2 := by ring
  change P.mean (fun a => (f a-P.mean f) * (f a-P.mean f)) ≤ P.mean (fun a => f a * f a)
  simp_rw [eq]
  rw [Law.mean_add,Law.mean_sub,Law.mean_scale,Law.mean_const]
  linarith [sq_nonneg (P.mean f)]

theorem centered_transpose (bd : second P (fun a => (D a)ᵀ) u) :
    second P (fun a => (D a - average P D)ᵀ) u := by
  have eq : (average P D)ᵀ = average P (fun a => (D a)ᵀ) := by ext; rfl
  simp_rw [transpose_sub,eq]
  exact centered bd

end RotaPacking.Norm
