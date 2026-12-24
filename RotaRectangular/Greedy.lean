module
public import RotaRectangular.Profiles

/-! A descending greedy scan saturates all superlevel sets simultaneously.
The induction removes a lightest element and appends it exactly when needed. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaRectangular

variable {E : Type*} [DecidableEq E] [Fintype E] {ρ : Finset E → ℕ}
variable (hl : RankLaw ρ)

include hl

omit [Fintype E] in
theorem indepSubset {A B : Finset E} (hi : ρ B = B.card) (h : A ⊆ B) : ρ A = A.card := by
  have le := hl.sub A (B \ A)
  rw [union_sdiff_of_subset h] at le
  have := card_sdiff_add_card_eq_card h
  have := hl.bound (B \ A)
  have := hl.bound A
  omega

theorem greedyCuts (x : E → ℝ) (S : Finset E) :
    ∃ I ⊆ S, ρ I = I.card ∧ ∀ t : ℝ, ρ (S ∩ cut x t) = (I ∩ cut x t).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hz : ρ ∅ = 0 := Nat.eq_zero_of_le_zero (hl.bound _)
    by_cases ne : S.Nonempty
    · obtain ⟨e,he,small⟩ := exists_min_image _ x ne
      let T := S.erase e
      obtain ⟨I,hI,ind,sat⟩ := ih T (erase_ssubset he)
      have sub : T ⊆ S := erase_subset _ _
      have is : I ⊆ S := hI.trans sub
      have full (A : Finset E) (h : A ⊆ S) (t : ℝ) (ht : t ≤ x e) :
          A ∩ cut x t = A :=
        inter_eq_left.mpr (fun i hi => mem_cut.mpr (ht.trans (small i (h hi))))
      have size := sat (x e)
      rw [full _ sub _ le_rfl, full _ is _ le_rfl] at size
      have same (t : ℝ) (ht : ¬t ≤ x e) : S ∩ cut x t = T ∩ cut x t := by
        ext z
        simp only [T,mem_inter,mem_erase,mem_cut]
        exact ⟨fun h => ⟨⟨fun eq => ht (eq ▸ h.2),h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
      by_cases eq : ρ S = ρ T
      · refine ⟨I,is,ind,fun t => ?_⟩
        by_cases ht : t ≤ x e
        · rw [full _ Subset.rfl _ ht,full _ is _ ht,eq,size]
        rw [same t ht,sat]
      · have out : e ∉ I := fun h => notMem_erase e S (hI h)
        have sub' : insert e I ⊆ S := insert_subset he is
        have inc : ρ I < ρ (insert e I) := by
          apply lt_of_le_of_ne (hl.mono (subset_insert _ _))
          intro h
          have hc := mem_cl.mp (cl_mono hl hI (mem_cl.mpr h.symm))
          rw [show insert e T = S from insert_erase he] at hc
          exact eq hc
        have i' : ρ (insert e I) = (insert e I).card := by
          have h := hl.bound (insert e I)
          rw [card_insert_of_notMem out] at h ⊢
          omega
        have ht : ρ S ≤ ρ T + 1 := by
          have h := hl.sub {e} T
          rw [singleton_union,show insert e T = S from insert_erase he] at h
          have h' := hl.bound {e}
          rw [card_singleton] at h'
          omega
        refine ⟨insert e I,sub',i',fun t => ?_⟩
        by_cases h : t ≤ x e
        · rw [full _ Subset.rfl _ h,full _ sub' _ h,← i']
          exact le_antisymm (by omega) (hl.mono sub')
        rw [same t h,sat,insert_inter_of_notMem (mt mem_cut.mp h)]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,Subset.rfl,hz,by simp [hz]⟩

end RotaRectangular
