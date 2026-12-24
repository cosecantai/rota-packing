module

public import RotaRectangular.Packing.Burden

/-! Taylor bound for the clipped scalar deletion increment. The
quadratic term stays proportional to the current normalized load even
when the latter is arbitrarily small. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Burden

variable {Ω I : Type*} [Fintype Ω] {P : Law Ω} {D : Finset I}
  {Z : Ω → Finset I} {p c X C x y δ : ℝ} {k : ℕ}

theorem remainder (ny : 0 ≤ y) (_nd : 0 ≤ δ) (sd : δ ≤ 1) (h : |x| ≤ δ*y) :
    Real.exp x ≤ 1 + x + δ^2 * (3 * (Real.exp (3*y) - 1)) := by
  have hy : y ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
  have hy2 : y^2 ≤ Real.exp (2*y)-1 := by
    rw [two_mul,Real.exp_add]
    nlinarith [pow_le_pow_left₀ ny hy 2]
  have inc : Real.exp (2*y) ≤ Real.exp (3*y) := Real.exp_le_exp.mpr (by linarith)
  have h2 : x^2 ≤ δ^2*y^2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  by_cases small : |x| ≤ 1
  · have e := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le small)
    linarith [mul_le_mul_of_nonneg_left
      (show y^2 ≤ 3 * (Real.exp (3*y) - 1) by linarith [sq_nonneg y]) (sq_nonneg δ)]
  have s : 1 ≤ δ^2*y^2 :=
    (one_le_pow₀ (le_of_not_ge small) (n:=2)).trans (by simpa using h2)
  have xy := h.trans (mul_le_of_le_one_left ny sd)
  have ex := Real.exp_le_exp.mpr ((le_abs_self x).trans xy)
  have ex3 : y^2 * Real.exp y ≤ Real.exp (3*y) - 1 := by
    have eq : Real.exp (2*y) * Real.exp y = Real.exp (3*y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [mul_le_mul_of_nonneg_right hy2 (Real.exp_pos y).le]
  have lo : Real.exp x - 1 - x ≤ 3 * Real.exp y := by
    linarith [(neg_le_abs x).trans xy]
  calc
    _ ≤ 1 + x + 3 * Real.exp y := by linarith
    _ ≤ 1 + x + (δ^2*y^2)*(3*Real.exp y) := by
      apply add_le_add_right
      exact le_mul_of_one_le_left (by positivity) s
    _ = 1 + x + δ^2 * (3 * (y^2 * Real.exp y)) := by ring
    _ ≤ _ := by gcongr

def constant (C : ℝ) := 3 * (3+C*Real.exp 3) * Real.exp (2*(3+C*Real.exp 3))

theorem constant_pos (nc : 0 ≤ C) : 0 < constant C := by unfold constant; positivity

theorem bonus (b : Burden P D Z p k) (nx : 0 ≤ X) (sx : X ≤ 2)
    (nc : 0 ≤ C) (size : D.card * p ≤ C*X) :
    P.mean (fun a => 3 * (Real.exp (3 * (X + (min k (Z a).card : ℕ))) - 1)) ≤
      constant C * X := by
  simp_rw [mul_add (3:ℝ),Real.exp_add]
  rw [Law.mean_scale,Law.mean_sub,Law.mean_scale,Law.mean_const]
  let d := 3+C*Real.exp 3
  have nd : 0 ≤ d := by unfold d; positivity
  have h := b.exponential (c:=3) (by norm_num)
  have e : 3*X + D.card*(p*(Real.exp 3 - 1)) ≤ d*X := by
    have nn := b.nn
    unfold d
    linarith [mul_le_mul_of_nonneg_right size (Real.exp_pos 3).le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) D.card) nn]
  have lin : Real.exp (d*X) - 1 ≤ d*X * Real.exp (2*d) := by
    have g := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(d*X))) (Real.exp_pos (d*X)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at g
    have m : Real.exp (d*X) ≤ Real.exp (2*d) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left m (mul_nonneg nd nx)]
  have compare := Real.exp_le_exp.mpr e
  rw [Real.exp_add] at compare
  change _ ≤ 3*d*Real.exp (2*d) * X
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (3*X)).le]

theorem mgf (b : Burden P D Z p k) (nx : 0 ≤ X) (sx : X ≤ 2)
    (nc : 0 ≤ C) (size : D.card * p ≤ C*X)
    {f : Ω → ℝ} (nd : 0 ≤ δ) (sd : δ ≤ 1)
    (bd : ∀ a, P.w a ≠ 0 → |f a| ≤ δ * (X + (min k (Z a).card : ℕ))) :
    P.mean (fun a => Real.exp (f a)) ≤ Real.exp (P.mean f + δ^2 * (constant C * X)) := by
  refine (P.mean_le (fun a ha => remainder (by positivity) nd sd (bd a ha))).trans ?_
  rw [Law.mean_add,Law.mean_add,Law.mean_const,Law.mean_scale]
  linarith [mul_le_mul_of_nonneg_left (b.bonus nx sx nc size) (sq_nonneg δ),
    Real.add_one_le_exp (P.mean f + δ^2 * (constant C * X))]

end RotaPacking.Burden
