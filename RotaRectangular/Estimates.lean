module
public import RotaRectangular.Rows

/-! Quantitative estimates from Section 4. All sums run over the complete
square of cells, including those whose gap is zero. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation MeasureTheory
namespace RotaRectangular

variable {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}
  {u : Occ m r → ℝ} {y : Fin m → Occ m r → ℝ}

def shortfall (ρ : Finset (Occ m r) → ℕ) (u : Occ m r → ℝ)
    (y : Fin m → Occ m r → ℝ) (p : Cell m) :=
  value ρ (y p.2) - overlap (y p.2) (mask u p.1)

theorem shortfall_nn (law : RowRank m r ρ) (hu : ∀ e, 0 ≤ u e)
    (hy : ∀ j, FlatProfile ρ (y j)) (p : Cell m) : 0 ≤ shortfall ρ u y p := by
  unfold shortfall
  rw [sub_nonneg,← overlap_integral (hy _).1 (mask_nn hu _)]
  apply setIntegral_mono_on (integrable_inter _ _ (fun S => (S.card : ℝ)) (by simp))
    (value_integrable law.toRankLaw _) measurableSet_Ioi
  intro t ht
  have eq := indepSubset law.toRankLaw (rowCuts law u p.1 t ht)
    (show cut (y p.2) t ∩ cut (mask u p.1) t ⊆ cut (mask u p.1) t from inter_subset_right)
  exact Nat.cast_le.mpr (eq.symm.trans_le (law.mono inter_subset_left))

theorem totals (law : RowRank m r ρ) (hm : 0 < m) (hu : ∀ e, 0 ≤ u e)
    (hy : ∀ j, FlatProfile ρ (y j))
    (deficit : (∑ j, value ρ (y j)) < ∑ e, u e) :
    0 < (∑ p, maxGap u y p) ∧
    (∑ p, shortfall ρ u y p) < (r : ℝ) * (∑ p, maxGap u y p) ∧
    (∑ j, ∑ i, rowCost ρ u i (y j)) < 2 * r * (∑ p, maxGap u y p) := by
  let A (p : Cell m) := (∑ e, mask u p.1 e) - overlap (y p.2) (mask u p.1)
  have single (p : Cell m) : A p ≤ (r : ℝ) * maxGap u y p := by
    unfold A
    rw [mask_sum,mask_overlap u (hy _).1,← sum_sub_distrib]
    have hg := gapSpec u y p
    have h (k : Fin r) (_ : k ∈ univ) :
        u (p.1,k) - min (y p.2 (p.1,k)) (u (p.1,k)) ≤ maxGap u y p := by
      rcases le_total (y p.2 (p.1,k)) (u (p.1,k)) with le|le
      · rw [min_eq_left le]; exact hg.2.1 k
      · rw [min_eq_right le,sub_self]; exact hg.1
    simpa using sum_le_sum h
  have sa := sum_le_sum (s := univ) (fun p _ => single p)
  rw [← mul_sum] at sa
  have sb : (∑ p, shortfall ρ u y p) < ∑ p, A p := by
    unfold shortfall A
    rw [sum_sub_distrib,sum_sub_distrib,sub_lt_sub_iff_right, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [mask_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    rw [Fintype.sum_prod_type] at deficit
    exact mul_lt_mul_of_pos_left deficit (by exact_mod_cast hm)
  have bound := sb.trans_le sa
  have positive := lt_of_le_of_lt (sum_nonneg (s := univ) (fun p _ =>
    shortfall_nn law hu hy p)) bound
  refine ⟨pos_of_mul_pos_right positive (Nat.cast_nonneg _),bound,?_⟩
  have eq : (∑ j, ∑ i, rowCost ρ u i (y j)) =
      (∑ p, A p) + ∑ p, shortfall ρ u y p := by
    rw [← sum_add_distrib, Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [A, rowCost,shortfall]
    ring
  rw [eq]
  linarith only [sa,bound]

theorem totalCost (ρ : Finset (Occ m r) → ℕ) (u : Occ m r → ℝ)
    {z : Occ m r → ℝ} (hz : ∀ e, 0 ≤ z e) :
    (∑ i, rowCost ρ u i z) = (∑ e, u e) +
      ((m : ℝ)*value ρ z - 2*overlap z u) := by
  simp only [rowCost,mask_sum,mask_overlap u hz, sum_sub_distrib,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  simp only [overlap,Fintype.sum_prod_type]
  ring

theorem centerBound (law : RowRank m r ρ) (hm : 0 < m) (hu : ∀ e, 0 ≤ u e)
    (hy : ∀ j, FlatProfile ρ (y j))
    (q : (∑ j, ∑ i, rowCost ρ u i (y j)) < 2 * r * (∑ p, maxGap u y p)) :
    (m : ℝ) * ((∑ i, discrepancy ρ (rowProfile ρ u i) (center ρ m u)) +
      ∑ j, discrepancy ρ (y j) (center ρ m u)) < 6 * r * (∑ p, maxGap u y p) := by
  let c := center ρ m u
  have hc : ∀ e, 0 ≤ c e := (center_flat law.toRankLaw law.loopless hm u).1
  have comp (j : Fin m) (_ : j ∈ univ) :
      (∑ i, rowCost ρ u i c) ≤ ∑ i, rowCost ρ u i (y j) := by
    rw [totalCost _ _ hc,totalCost _ _ (hy j).1]
    exact add_le_add le_rfl (centerIntegrated law.toRankLaw law.loopless hm hu (hy j).1)
  have d := sum_le_sum comp
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  have row := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun i _ => rowDiscrepancy law hu i hc)) (Nat.cast_nonneg (α := ℝ) m)
  have col := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ)
    (fun i _ => colDiscrepancy law hu i (hy j).1 hc))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at col
  change (m : ℝ) * ((∑ i, discrepancy ρ (rowProfile ρ u i) c) +
    ∑ j, discrepancy ρ (y j) c) < _
  linarith only [d,row,col,q]

end RotaRectangular
