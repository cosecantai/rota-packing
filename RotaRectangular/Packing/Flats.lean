module

public import RotaRectangular.Packing.Representatives

/-! It suffices to test the outside count on flats. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I : Type*} [DecidableEq E] [Fintype E] [Fintype I]
  {ρ : Finset E → ℕ} {B : I → Finset E} {k : ℕ}

def closure (ρ : Finset E → ℕ) (U : Finset E) :=
  univ.filter fun e => ρ (insert e U) = ρ U

def Flat (ρ : Finset E → ℕ) (F : Finset E) :=
  ∀ e, ρ (insert e F) = ρ F → e ∈ F

theorem subset_closure (ρ : Finset E → ℕ) (U : Finset E) : U ⊆ closure ρ U :=
  fun e he => mem_filter.mpr ⟨mem_univ _,by rw [insert_eq_of_mem he]⟩

theorem rank_closure (law : RankLaw ρ) (U : Finset E) :
    ρ (closure ρ U) = ρ U := by
  have h := span_union law (A := closure ρ U) (B := U)
    (fun _ he => (mem_filter.mp he).2)
  rw [union_eq_left.mpr (subset_closure _ _)] at h
  exact h

theorem flat_closure (law : RankLaw ρ) (U : Finset E) : Flat ρ (closure ρ U) := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,le_antisymm ?_ (law.mono (subset_insert _ _))⟩
  have sub := insert_subset_insert e (subset_closure ρ U)
  exact (law.mono sub).trans_eq (he.trans (rank_closure law _))

omit [Fintype I] in
theorem enough_of_flats (law : RankLaw ρ)
    (h : ∀ (S : Finset I) (F : Finset E), Flat ρ F → ρ F < S.card →
      k * (S.card - ρ F) ≤ (S.biUnion B \ F).card) :
    Enough ρ B k := by
  intro S U
  by_cases lt : ρ U < S.card
  · have le := h S (closure ρ U) (flat_closure law U) (by rwa [rank_closure law])
    rw [rank_closure law,Nat.mul_sub] at le
    have sub : S.biUnion B \ closure ρ U ⊆ S.biUnion B \ U := by
      intro e he
      obtain ⟨hb,hc⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨hb,fun hu => hc (subset_closure ρ U hu)⟩
    have := le.trans (card_le_card sub)
    omega
  · exact (Nat.mul_le_mul_left _ (le_of_not_gt lt)).trans (Nat.le_add_right _ _)

/-- P20 in the form used by the draft, testing only deficient flats. -/
theorem representatives_of_flats (law : RankLaw ρ) (sep : Separated B)
    (top : ∀ U, ρ U ≤ Fintype.card I) (hk : 0 < k)
    (h : ∀ (S : Finset I) (F : Finset E), Flat ρ F → ρ F < S.card →
      k * (S.card - ρ F) ≤ (S.biUnion B \ F).card) :
    ∃ w, RepLaw ρ B w ∧
      ∀ e, (∑ U, w U * indicator U e) ≤ 1 / (k : ℝ) :=
  representatives law sep top hk (enough_of_flats law h)

end RotaPacking
