module

public import RotaRectangular.Packing.Law
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! First-order control of a product of reciprocal denominators with a
quadratic remainder. The lemma is applied only on passage of the tests. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Reciprocal

variable {I : Type*} [Fintype I] {x : ℝ} {u : I → ℝ}

def product (u : I → ℝ) := ∏ i, (1 + u i)⁻¹

def remainder (u : I → ℝ) := (2 + 4 * (Fintype.card I : ℝ)) * ∑ i, (u i)^2

theorem reciprocal_upper (small : |x| ≤ 1/2) :
    (1+x)⁻¹ ≤ Real.exp (-x + 2*x^2) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  have ge := (abs_le.mp small).1
  rw [← one_div,div_le_iff₀ (by linarith : 0 < 1+x)]
  linarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2*x by linarith)]

theorem reciprocal_lower (small : |x| ≤ 1/2) :
    Real.exp (-x) ≤ (1+x)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith [(abs_le.mp small).1])
    (by linarith [Real.add_one_le_exp x])

theorem lower (small : ∀ i, |u i| ≤ 1/2) :
    1 - ∑ i, u i ≤ product u := by
  calc
    _ ≤ Real.exp (-(∑ i, u i)) := by linarith [Real.add_one_le_exp (-(∑ i, u i))]
    _ = ∏ i, Real.exp (-u i) := by rw [← Real.exp_sum,sum_neg_distrib]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun _ _ => reciprocal_lower (small _))

theorem cauchy (u : I → ℝ) :
    (∑ i, |u i|)^2 ≤ (Fintype.card I:ℝ) * ∑ i, (u i)^2 := by
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |u i|)

theorem upper (small : ∀ i, |u i| ≤ 1/2) (sumSmall : ∑ i, |u i| ≤ 1/2) :
    product u ≤ 1 - (∑ i, u i) + remainder u := by
  let v (i : I) := -u i + 2*(u i)^2
  have le : product u ≤ Real.exp (∑ i, v i) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => inv_nonneg.mpr (by linarith [(abs_le.mp (small i)).1]))
      (fun i _ => reciprocal_upper (small i))
  have abs (i : I) : |v i| ≤ 2 * |u i| := by
    refine (abs_add_le ..).trans ?_
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*(u i)^2)]
    linarith [mul_le_mul_of_nonneg_left (small i) (abs_nonneg (u i)),sq_abs (u i)]
  have a : |∑ i, v i| ≤ 2 * ∑ i, |u i| := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i _ => abs i))
  have sqb : |∑ i, v i|^2 ≤ 4 * ((Fintype.card I:ℝ) * ∑ i, (u i)^2) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) a 2).trans ?_
    rw [mul_pow]
    linarith [cauchy u]
  have exp := Real.abs_exp_sub_one_sub_id_le (x := ∑ i, v i) (by linarith)
  have error := (le_abs_self _).trans exp
  have eq : ∑ i, v i = -(∑ i, u i) + 2 * ∑ i, (u i)^2 := by
    simp only [v,sum_add_distrib,sum_neg_distrib,mul_sum]
  rw [sq_abs] at sqb
  unfold remainder
  linarith

theorem expansion (sumSmall : ∑ i, |u i| ≤ 1/2) :
    |product u - (1 - ∑ i, u i)| ≤ remainder u := by
  have small (i : I) : |u i| ≤ 1/2 :=
    (single_le_sum (f:=fun j => |u j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans sumSmall
  rw [abs_of_nonneg (sub_nonneg.mpr (lower small))]
  exact sub_le_iff_le_add'.mpr (upper small sumSmall)

end RotaPacking.Reciprocal
