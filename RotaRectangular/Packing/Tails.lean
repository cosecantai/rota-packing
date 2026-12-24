module

public import RotaRectangular.Packing.Coins

/-! Chernoff bounds used in the small and large groups of Section 10.
Both tails permit a disjoint set whose marks must all be present. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

variable {Ω E : Type*} [Fintype Ω] [DecidableEq E]
  {P : Law Ω} {X : Ω → Finset E} {D T U : Finset E} {q : ℝ}

theorem exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

theorem exp_half_le : Real.exp (1 / 2) ≤ 7 / 4 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 2) (by norm_num)
  linarith [(le_abs_self _).trans h]

namespace Marks

theorem tilt {A : Ω → Prop} (h : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1)
    (u : U ⊆ D) (s : T ⊆ D) (dis : Disjoint U T)
    (t z : ℝ) (hit : ∀ ω, A ω → U ⊆ X ω ∧ z ≤ hits T (X ω) * t) :
    P.pr A ≤ q ^ U.card * Real.exp (T.card * (q * (Real.exp t - 1)) - z) := by
  refine (P.restricted_exp hit).trans ?_
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.constant_moment hq t u s dis) (Real.exp_pos _).le

theorem lower {A : Ω → Prop} (h : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1)
    (u : U ⊆ D) (s : T ⊆ D) (dis : Disjoint U T) (b : ℝ)
    (hit : ∀ ω, A ω → U ⊆ X ω ∧ hits T (X ω) ≤ b) :
    P.pr A ≤ q ^ U.card * Real.exp (b - (T.card : ℝ) * q / 2) := by
  refine (h.tilt hq u s dis (-1) (-b) (fun ω hω => ⟨(hit ω hω).1,
    by simpa using (hit ω hω).2⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.1 _)
  apply Real.exp_le_exp.mpr
  have le := mul_le_mul_of_nonneg_left exp_neg_one_le
    (mul_nonneg (Nat.cast_nonneg T.card) hq.1)
  linarith

theorem upper {A : Ω → Prop} (h : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1)
    (u : U ⊆ D) (s : T ⊆ D) (dis : Disjoint U T) (b : ℝ)
    (hit : ∀ ω, A ω → U ⊆ X ω ∧ b ≤ hits T (X ω)) :
    P.pr A ≤ q ^ U.card * Real.exp (3 * T.card * q / 4 - b / 2) := by
  refine (h.tilt hq u s dis (1/2) (b/2) (fun ω hω => ⟨(hit ω hω).1,
    by linarith [(hit ω hω).2]⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.1 _)
  apply Real.exp_le_exp.mpr
  have le := mul_le_mul_of_nonneg_left exp_half_le
    (mul_nonneg (Nat.cast_nonneg T.card) hq.1)
  linarith

theorem lower_tail {A : Ω → Prop} (h : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1)
    (s : T ⊆ D) (b : ℝ) (hit : ∀ ω, A ω → hits T (X ω) ≤ b) :
    P.pr A ≤ Real.exp (b - (T.card : ℝ) * q / 2) := by
  simpa using h.lower hq (empty_subset _) s (disjoint_empty_left _) b
    (fun ω hω => ⟨empty_subset _,hit ω hω⟩)

theorem upper_tail {A : Ω → Prop} (h : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1)
    (s : T ⊆ D) (b : ℝ) (hit : ∀ ω, A ω → b ≤ hits T (X ω)) :
    P.pr A ≤ Real.exp (3 * T.card * q / 4 - b / 2) := by
  simpa using h.upper hq (empty_subset _) s (disjoint_empty_left _) b
    (fun ω hω => ⟨empty_subset _,hit ω hω⟩)

end Marks

omit [DecidableEq E] in
theorem tilted_sum (T : Finset E) (p : ℝ) :
    ∑ U ∈ T.powerset, p ^ U.card = (1 + p) ^ T.card := by
  classical
  simpa using (prod_one_add (f := fun _ : E => p) T).symm

omit [DecidableEq E] in
theorem small_sum (T : Finset E) {V : Finset (Finset E)}
    (sub : V ⊆ T.powerset) {a : ℝ} (size : ∀ U ∈ V, (U.card : ℝ) ≤ a)
    (hq : 0 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    ∑ U ∈ V, q ^ U.card ≤
      Real.exp (a * t + (T.card : ℝ) * (q * Real.exp (-t))) := by
  have nn := mul_nonneg hq (Real.exp_pos (-t)).le
  calc
    _ ≤ ∑ U ∈ V, Real.exp (a * t) * (q * Real.exp (-t)) ^ U.card := by
      apply sum_le_sum
      intro U hu
      rw [mul_pow,← Real.exp_nat_mul,mul_left_comm,← Real.exp_add]
      refine le_mul_of_one_le_right (pow_nonneg hq _) (Real.one_le_exp_iff.mpr ?_)
      linarith [mul_le_mul_of_nonneg_right (size U hu) ht]
    _ ≤ ∑ U ∈ T.powerset, Real.exp (a * t) * (q * Real.exp (-t)) ^ U.card :=
      sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg nn _))
    _ ≤ _ := by
      rw [← mul_sum,tilted_sum,Real.exp_add,Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply pow_le_pow_left₀ (add_nonneg zero_le_one nn)
      rw [add_comm]
      exact Real.add_one_le_exp _

end RotaPacking
