module

public import RotaRectangular.Packing.Budget

/-! A deterministic conditional-expectation version of the final
sequential allocation. A guard monitors one witness set of one column.
The potential for each guard pays for all its prospective future losses. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

/-- The limit is measured in tokens and can be nonintegral. -/
structure Guard (J E : Type*) where
  owner : J
  watch : Finset E
  limit : ℝ

namespace Guard

variable {J E : Type*} [DecidableEq J] [DecidableEq E] [Fintype E]
  {I : Type*} [Fintype I] {ρ : Finset E → ℕ} {B : I → Finset E} {w : Finset E → ℝ}
  {t : ℝ} {k : ℕ} {D : J → Finset E} {T : Finset J} {F : Finset E} {j : J}

/-- Charge for the possible damage caused by the choice at j. -/
def charge (g : Guard J E) (D : J → Finset E) (k : ℕ) (t : ℝ) (j : J) :=
  2 * (t * (hits g.watch (D j) / k))

def account (g : Guard J E) (D : J → Finset E) (k : ℕ) (t : ℝ)
    (T : Finset J) (F : Finset E) :=
  if g.owner ∈ T then
    Real.exp (t * (hits g.watch F - g.limit) + ∑ j ∈ T, g.charge D k t j)
  else 0

omit [Fintype E] in
theorem account_nn (g : Guard J E) : 0 ≤ g.account D k t T F := by
  unfold account
  split <;> positivity

omit [Fintype E] in
theorem safe (g : Guard J E) (pos : 0 < t) (mem : g.owner ∈ T)
    (low : g.account D k t T F < 1) : hits g.watch F < g.limit := by
  rw [account,ite_eq_left mem,Real.exp_lt_one_iff] at low
  by_contra! bad
  have nn : 0 ≤ ∑ j ∈ T, g.charge D k t j := by
    apply sum_nonneg
    intro j _
    unfold charge hits
    positivity
  exact low.not_ge (add_nonneg (mul_nonneg pos.le (sub_nonneg.mpr bad)) nn)

/-- Removing one column from the remaining set and charging its chosen
tokens cannot increase a guard's expected account. -/
theorem step (g : Guard J E) (pos : 0 < t) (hj : j ∉ T)
    (hw : RepLaw ρ B w) (cap : ∀ e, (∑ U, w U * indicator U e) ≤ 1 / (k : ℝ))
    (sub : univ.biUnion B ⊆ D j)
    (small : g.owner ≠ j → t * hits g.watch (D j) ≤ 1) :
    ∑ U, w U * g.account D k t T (F ∪ U) ≤ g.account D k t (insert j T) F := by
  by_cases own : g.owner ∈ T
  · have ne : g.owner ≠ j := by rintro rfl; exact hj own
    have own' : g.owner ∈ insert j T := mem_insert_of_mem own
    let base := t * (hits g.watch F - g.limit) + ∑ i ∈ T, g.charge D k t i
    have next (U : Finset E) : g.account D k t T (F ∪ U) ≤
        Real.exp base * Real.exp (t * hits g.watch U) := by
      rw [account,ite_eq_left own,← Real.exp_add,Real.exp_le_exp]
      unfold base
      linarith [mul_le_mul_of_nonneg_left (hits_union g.watch F U) pos.le]
    have old : g.account D k t (insert j T) F = Real.exp base *
        Real.exp (g.charge D k t j) := by
      rw [account,ite_eq_left own',sum_insert hj,← Real.exp_add]
      unfold base
      congr 1
      ring
    rw [old]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (exp_hits hw cap g.watch sub pos (small ne)) (Real.exp_pos base).le)
    rw [mul_sum]
    exact sum_le_sum fun U _ => (mul_le_mul_of_nonneg_left (next U) (hw.nn U)).trans_eq
      (by ring)
  · simpa [account,own] using
      (g.account_nn (D := D) (k := k) (t := t) (T := insert j T) (F := F))

end Guard
end RotaPacking
