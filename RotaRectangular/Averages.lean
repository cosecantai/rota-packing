module
public import RotaRectangular.Partition
public import RotaRectangular.Lovasz

/-! The strict deficit in Section 3, averaged over the rank tests. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaRectangular
variable {A E : Type*} [Fintype A] [DecidableEq E] [Fintype E]

def avg (U : A → Finset E) (p : TestSimplex A) (e : E) :=
  ∑ a, if e ∈ U a then p.val a else 0

omit [Fintype E] in
theorem avg_nn (U : A → Finset E) (p : TestSimplex A) (e : E) : 0 ≤ avg U p e :=
  sum_nonneg fun a _ => by split; exact p.property.1 _; exact le_rfl

omit [Fintype E] in
theorem avg_ct (U : A → Finset E) : Continuous (avg U) := by
  apply continuous_pi
  intro e
  apply continuous_finsetSum
  intro a _
  by_cases h : e ∈ U a
  · simp only [h, ite_true]
    exact (continuous_apply a).comp continuous_subtype_val
  · simp [h,continuous_const]

omit [Fintype E] in
theorem avg_sum (U : A → Finset E) (p : TestSimplex A) (I : Finset E) :
    ∑ e ∈ I, avg U p e = ∑ a, p.val a * ((I ∩ U a).card : ℝ) := by
  unfold avg
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem avg_value {ρ : Finset E → ℕ} (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    (U : A → Finset E) (p : TestSimplex A) :
    value ρ (closeProfile ρ (avg U p)) ≤ ∑ a, p.val a * ρ (U a) := by
  obtain ⟨I,hi,hval⟩ := value_attained hl (avg_nn U p)
  rw [value_close hl h0,hval,avg_sum]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (p.property.1 a)
  rw [← indepSubset hl hi (show I ∩ U a ⊆ I from inter_subset_left)]
  exact Nat.cast_le.mpr (hl.mono inter_subset_right)

omit [Fintype E] in
theorem support_hit (U V : A → Finset E) (p : TestSimplex A) (e : E)
    (gap : avg V p e < avg U p e) : ∃ a, 0 < p.val a ∧ e ∈ U a ∧ e ∉ V a := by
  by_contra! bad
  apply gap.not_ge
  apply sum_le_sum
  intro a _
  have nn := p.property.1 a
  split_ifs with hu hv
  · exact le_rfl
  · exact le_of_not_gt fun h => hv (bad a h hu)
  · exact nn
  · exact le_rfl

variable {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}
def demand (p : TestSimplex (Test m r ρ)) := avg (fun a => a.val.1) p
def colProfile (p : TestSimplex (Test m r ρ)) (j : Fin m) :=
  closeProfile ρ (avg (fun a => a.val.2 j) p)

theorem strictDeficit (hl : RowRank m r ρ) (p : TestSimplex (Test m r ρ)) :
    (∑ j, value ρ (colProfile p j)) < ∑ e, demand p e := by
  have upper := sum_le_sum (s := univ) (fun j _ =>
    avg_value hl.toRankLaw hl.loopless (fun a : Test m r ρ => a.val.2 j) p)
  refine upper.trans_lt ?_
  unfold demand
  rw [avg_sum, sum_comm]
  simp only [univ_inter, ← mul_sum]
  have gap (a : Test m r ρ) (_ : a ∈ univ) :
      p.val a * (∑ j, (ρ (a.val.2 j) : ℝ)) + p.val a ≤ p.val a * a.val.1.card := by
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ (p.property.1 _)
    exact_mod_cast (show (∑ j, ρ (a.val.2 j)) + 1 ≤ a.val.1.card from a.property)
  have h := sum_le_sum gap
  rw [sum_add_distrib,p.property.2] at h
  exact lt_of_lt_of_le (lt_add_one _) h

end RotaRectangular
