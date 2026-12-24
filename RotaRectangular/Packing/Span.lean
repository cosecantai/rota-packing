module

public import RotaRectangular.Packing.Early

/-! Finite spanning sets and a counting bound for small subsets.
These are used to encode near-full flats by a few omissions. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E : Type*} [DecidableEq E] {ρ : Finset E → ℕ}

/-- Complete a subset to full rank inside D by adding at most the rank
gap in elements. No structure of the ambient label type is required. -/
theorem extend_rank (law : RankLaw ρ) (D S : Finset E) (sub : S ⊆ D) :
    ∃ U ⊆ D, U.card + ρ S ≤ ρ D ∧ ρ (S ∪ U) = ρ D := by
  by_cases eq : ρ S = ρ D
  · exact ⟨∅,empty_subset _,by simpa using eq.le,by simpa using eq⟩
  have step : ∃ e ∈ D, ρ (insert e S) ≠ ρ S := by
    by_contra! bad
    have h := span_union law bad
    rw [union_eq_left.mpr sub] at h
    exact eq h.symm
  obtain ⟨e,he,ne⟩ := step
  have lt : ρ S < ρ (insert e S) :=
    lt_of_le_of_ne (law.mono (subset_insert _ _)) ne.symm
  have next := insert_subset he sub
  have up := law.mono next
  obtain ⟨U,hu,size,rank⟩ := extend_rank law D (insert e S) next
  refine ⟨insert e U,insert_subset he hu,?_,?_⟩
  · have := card_insert_le e U
    omega
  · rw [union_insert,← insert_union,rank]
termination_by ρ D - ρ S
decreasing_by omega

theorem spanning_subset (law : RankLaw ρ) (D : Finset E) :
    ∃ U ⊆ D, U.card = ρ D ∧ ρ U = ρ D := by
  obtain ⟨U,sub,le,eq⟩ := extend_rank law D ∅ (empty_subset _)
  rw [empty_union] at eq
  have := law.bound U
  exact ⟨U,sub,by omega,eq⟩

variable [Fintype E]

theorem recover_flat {D F T : Finset E} (law : RankLaw ρ) (flat : RelFlat ρ D F)
    (sub : T ⊆ F) (rk : ρ T = ρ F) : D ∩ closure ρ T = F := by
  ext e
  constructor
  · intro he
    obtain ⟨hd,hc⟩ := mem_inter.mp he
    exact flat.2 e hd (span_mono law (mem_filter.mp hc).2 sub)
  · intro he
    have ins := insert_subset he sub
    exact mem_inter.mpr ⟨flat.1 he,mem_filter.mpr ⟨mem_univ _,
      le_antisymm ((law.mono ins).trans_eq rk.symm) (law.mono (subset_insert _ _))⟩⟩

def smallSets (X : Finset E) (b : ℕ) := X.powerset.filter fun S => S.card ≤ b

omit [Fintype E] [DecidableEq E] in
theorem mem_smallSets {U X : Finset E} {b : ℕ} : U ∈ smallSets X b ↔ U ⊆ X ∧ U.card ≤ b := by
  simp [smallSets]

omit [Fintype E] in
theorem smallSets_card (X : Finset E) (b : ℕ) :
    (smallSets X b).card ≤ (X.card + 1) ^ b := by
  induction b with
  | zero =>
    have eq : smallSets X 0 = {∅} := by
      ext S
      simp [mem_smallSets]
      rintro rfl
      exact empty_subset _
    simp [eq]
  | succ b ih =>
    let q := smallSets X b
    let p (a : E × Finset E) := insert a.1 a.2
    have sub : smallSets X (b+1) ⊆ (X ×ˢ q).image p ∪ q := by
      intro U hu
      obtain ⟨hx,le⟩ := mem_smallSets.mp hu
      by_cases ne : U.Nonempty
      · obtain ⟨e,he⟩ := ne
        have few : U.erase e ∈ q := mem_smallSets.mpr
          ⟨(erase_subset _ _).trans hx, by have := card_erase_add_one he; omega⟩
        exact mem_union_left _ (mem_image.mpr ⟨(e,U.erase e),mem_product.mpr ⟨hx he,few⟩,
          insert_erase he⟩)
      · exact mem_union_right _ (mem_smallSets.mpr ⟨hx,by
          rw [not_nonempty_iff_eq_empty.mp ne]; simp⟩)
    calc
      _ ≤ ((X ×ˢ q).image p).card + q.card := (card_le_card sub).trans (card_union_le _ _)
      _ ≤ (X ×ˢ q).card + q.card := Nat.add_le_add_right card_image_le _
      _ = (X.card + 1) * q.card := by rw [card_product,add_mul,one_mul]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

end RotaPacking
