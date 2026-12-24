module
public import RotaRectangular.Averages

/-! Row independence and the common objective used to bound discrepancies. -/
@[expose] public section
noncomputable section

open Finset RotaAllocation
namespace RotaRectangular

variable {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}
  (law : RowRank m r ρ) {u : Occ m r → ℝ} (hu : ∀ e, 0 ≤ u e)

def mask (u : Occ m r → ℝ) (i : Fin m) (e : Occ m r) :=
  if e.1 = i then u e else 0

def rowProfile (ρ : Finset (Occ m r) → ℕ) (u : Occ m r → ℝ) (i : Fin m) :=
  closeProfile ρ (mask u i)

def maxGap (u : Occ m r → ℝ) (y : Fin m → Occ m r → ℝ) (p : Cell m) :=
  (insert (0 : ℝ) (univ.image (fun k => u (p.1,k) - y p.2 (p.1,k)))).max'
    ⟨0,mem_insert_self ..⟩

theorem gapSpec (u : Occ m r → ℝ) (y : Fin m → Occ m r → ℝ) (p : Cell m) :
    0 ≤ maxGap u y p ∧ (∀ k, u (p.1,k) - y p.2 (p.1,k) ≤ maxGap u y p) ∧
    (0 < maxGap u y p → ∃ k, u (p.1,k) - y p.2 (p.1,k) = maxGap u y p) := by
  unfold maxGap
  refine ⟨le_max' _ _ (mem_insert_self ..),fun k =>
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun k => u (p.1,k) - y p.2 (p.1,k)) (mem_univ k))),?_⟩
  intro h
  obtain ⟨k,_,eq⟩ := mem_image.mp ((mem_insert.mp (max'_mem _ _)).resolve_left h.ne')
  exact ⟨k,eq⟩

theorem mask_sum (u : Occ m r → ℝ) (i : Fin m) :
    ∑ e, mask u i e = ∑ k, u (i,k) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp [mask]

theorem mask_overlap (u : Occ m r → ℝ) {y : Occ m r → ℝ} (hy : ∀ e, 0 ≤ y e)
    (i : Fin m) : overlap y (mask u i) = ∑ k, min (y (i,k)) (u (i,k)) := by
  unfold overlap
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [mask]
  · intro j _ ne
    simp [mask,ne,min_eq_right (hy _)]

include hu in
theorem mask_nn (i : Fin m) (e : Occ m r) : 0 ≤ mask u i e := by
  unfold mask
  split
  · exact hu _
  · exact le_rfl

include law

theorem row_subset {i : Fin m} {S : Finset (Occ m r)} (h : ∀ z ∈ S, z.1 = i) :
    ρ S = S.card := by
  have eq : ρ (univ.image (fun k : Fin r => (i,k))) =
      (univ.image (fun k : Fin r => (i,k))).card := by
    rw [law.rows,card_image_of_injective _ (fun a b eq => congrArg Prod.snd eq)]
    simp
  apply indepSubset law.toRankLaw eq
  intro z hz
  exact mem_image.mpr ⟨z.2,mem_univ _,Prod.ext (h z hz).symm rfl⟩

theorem rowCuts (u : Occ m r → ℝ) (i : Fin m) (t : ℝ) (ht : 0 < t) :
    ρ (cut (mask u i) t) = (cut (mask u i) t).card := by
  apply row_subset law (i := i)
  intro z hz
  by_contra ne
  exact ht.not_ge (by simpa [mask,ne] using mem_cut.mp hz)

include hu

theorem row_eq (i : Fin m) (k : Fin r) : rowProfile ρ u i (i,k) = u (i,k) := by
  have lo := close_ge law.toRankLaw law.loopless (mask u i) (i,k)
  have eq : mask u i (i,k) = u (i,k) := by simp [mask]
  rw [eq] at lo
  refine le_antisymm (le_of_not_gt fun bad => ?_) lo
  let t := rowProfile ρ u i (i,k)
  have ht := (hu _).trans_lt bad
  have hc : (i,k) ∈ cut (closeProfile ρ (mask u i)) t := mem_cut.mpr le_rfl
  rw [close_cut law.toRankLaw law.loopless _ ht,mem_cl] at hc
  have hi : ∀ z ∈ insert (i,k) (cut (mask u i) t), z.1 = i := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · rfl
    by_contra hn
    exact ht.not_ge (by simpa [mask,hn] using mem_cut.mp h)
  have out : (i,k) ∉ cut (mask u i) t := fun h => bad.not_ge (eq ▸ mem_cut.mp h)
  rw [row_subset law hi, rowCuts law _ _ t ht, card_insert_of_notMem out] at hc
  omega

omit hu in
theorem directGap {y : Fin m → Occ m r → ℝ} (hy : ∀ j, FlatProfile ρ (y j))
    (i j : Fin m) (e : Occ m r) :
    rowProfile ρ u i e ≤ y j e + maxGap u y (i,j) := by
  have h := gapSpec u y (i,j)
  have eq := close_id law.toRankLaw law.loopless (hy j)
  rw [← congrFun eq e]
  apply lift_le (cl_mono law.toRankLaw) (cl_empty law.toRankLaw law.loopless) h.1
  rintro ⟨a,k⟩
  by_cases ha : a = i
  · subst a
    simpa [mask] using sub_le_iff_le_add'.mp (h.2.1 k)
  · simpa [mask,ha] using add_nonneg ((hy j).1 (a,k)) h.1

/-- Integrated objective at a row and an arbitrary comparison profile. -/
def rowCost (ρ : Finset (Occ m r) → ℕ) (u : Occ m r → ℝ) (i : Fin m)
    (y : Occ m r → ℝ) := (∑ e, mask u i e) + value ρ y - 2*overlap y (mask u i)

theorem rowDiscrepancy (i : Fin m) {y : Occ m r → ℝ} (hy : ∀ e, 0 ≤ y e) :
    discrepancy ρ (rowProfile ρ u i) y ≤ rowCost ρ u i y := by
  have hx := (close_flat law.toRankLaw law.loopless (mask u i)).1
  have eq : overlap (closeProfile ρ (mask u i)) (mask u i) = ∑ e, mask u i e :=
    sum_congr rfl fun e _ => min_eq_right (close_ge law.toRankLaw law.loopless _ e)
  have h := value_cap law.toRankLaw (mask_nn hu i) (rowCuts law u i) hx hy
  rw [eq] at h
  rw [dist_eq law.toRankLaw]
  unfold rowCost rowProfile
  rw [value_close law.toRankLaw law.loopless, value_of_indep (mask_nn hu i) (rowCuts law u i)]
  linarith

theorem colDiscrepancy (i : Fin m) {y z : Occ m r → ℝ} (hy : ∀ e, 0 ≤ y e)
    (hz : ∀ e, 0 ≤ z e) :
    discrepancy ρ y z ≤ rowCost ρ u i y + rowCost ρ u i z := by
  have h := value_cap law.toRankLaw (mask_nn hu i) (rowCuts law u i) hy hz
  rw [dist_eq law.toRankLaw]
  unfold rowCost
  linarith

end RotaRectangular
