module

public import RotaRectangular.Allocation
public import RotaRectangular.Scores
public import Mathlib.Combinatorics.Matroid.Minor.Contract

/-! The assembly in Sections 2, 3 and 7 for actual Mathlib matroids.
We allow arbitrary sets in deficient tests. Taking closures preserves
their ranks, so this does not strengthen the permission requirement. -/
@[expose] public section
noncomputable section
namespace RotaRectangular

open Finset RotaAllocation

abbrev Occ (m r : ℕ) := Fin m × Fin r
abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev Test (m r : ℕ) (ρ : Finset (Occ m r) → ℕ) :=
  {a : Finset (Occ m r) × (Fin m → Finset (Occ m r)) // ∑ j, ρ (a.2 j) < a.1.card}

variable {m r : ℕ}

def Hits {ρ : Finset (Occ m r) → ℕ} (c : Cell m) (k : Fin r) (a : Test m r ρ) : Prop :=
  (c.1,k) ∈ a.val.1 ∧ (c.1,k) ∉ a.val.2 c.2

/-- A finite ground set of occurrences partitioned into prescribed bases. -/
structure RowRank (m r : ℕ) (ρ : Finset (Occ m r) → ℕ) : Prop extends RankLaw ρ where
  full : ρ univ = r
  rows : ∀ i, ρ (univ.image (fun k : Fin r => (i,k))) = r
  loopless : ∀ z, ρ {z} = 1

/-- The remaining analytic construction for Sections 3–6. No occurrence
allocation, rank-test selection or perturbed tie hypothesis is assumed. -/
def HasScores (m r : ℕ) (ρ : Finset (Occ m r) → ℕ) : Prop :=
  ∃ b : TestSimplex (Test m r ρ) → Cell m → Fin r → ℝ,
    (∀ i e, Continuous fun p => b p i e) ∧
    (∀ p i e, 0 < b p i e → ∃ a, 0 < p.val a ∧ Hits i e a) ∧
    ∀ p, ScoreBudget m r (b p)

def AnalyticStep (m r : ℕ) : Prop :=
  ∀ ρ, RowRank m r ρ → HasScores m r ρ

variable {α : Type*}

/-- Every occurrence belongs to precisely one column. Both the row projection
and the label projection are injective there, and its labels form a basis. -/
def Rainbow (M : Matroid α) (π : Occ m r → α) (Q : Fin m → Finset (Occ m r)) : Prop :=
  Partition univ Q ∧ ∀ j, (Q j).card = r ∧ Set.InjOn (Prod.fst : Occ m r → Fin m) ↑(Q j) ∧
    Set.InjOn π ↑(Q j) ∧ M.IsBase (π '' (Q j : Set (Occ m r)))

theorem rankOfRows (M : Matroid α) (π : Occ m r → α)
    (hm : 0 < m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k))) :
    RowRank m r (occRank M π) := by
  have row (i : Fin m) : occRank M π (univ.image (fun k : Fin r => (i,k))) = r := by
    have he : π '' (↑(univ.image (fun k : Fin r => (i,k))) : Set (Occ m r)) =
        Set.range (fun k => π (i,k)) := by
      rw [coe_image, coe_univ, Set.image_image, Set.image_univ]
    have hh := occRank_cast M π (univ.image (fun k : Fin r => (i,k)))
    rw [he, (rows i).eRk_eq_eRank, rank] at hh
    exact_mod_cast hh
  refine ⟨occRank_law M π, le_antisymm ?_ ?_, row, ?_⟩
  · have h := M.eRk_le_eRank (π '' ((univ : Finset (Occ m r)) : Set (Occ m r)))
    rw [← occRank_cast, rank] at h
    exact_mod_cast h
  · exact (row ⟨0,hm⟩).symm.trans_le ((occRank_law M π).mono (subset_univ _))
  · rintro ⟨i,k⟩
    have hh := occRank_cast M π {(i,k)}
    rw [coe_singleton, Set.image_singleton,
      ((rows i).indep.subset (Set.singleton_subset_iff.mpr ⟨k,rfl⟩)).eRk_eq_encard,
      Set.encard_singleton] at hh
    exact_mod_cast hh

/-- The rectangular theorem reduced to the score construction. The zero-rank
case is unconditional and does not require a simplex of deficient tests. -/
theorem rectangularOfScores (M : Matroid α) (π : Occ m r → α)
    (hm : 0 < m) (width : 36*r ≤ m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k)))
    (scores : 0 < r → AnalyticStep m r) :
    ∃ Q, Rainbow M π Q := by
  classical
  let ρ := occRank M π
  have law : RowRank m r ρ := rankOfRows M π hm rank rows
  have perms : ∃ P : Fin m → Finset (Occ m r), (∀ j, Set.InjOn (Prod.fst : Occ m r → Fin m) ↑(P j)) ∧
      ∀ U : Finset (Occ m r), U.card ≤ ∑ j, ρ (U ∩ P j) := by
    by_cases h : 0 < r
    · have zero : ρ ∅ = 0 := Nat.eq_zero_of_le_zero (law.bound _)
      have : Nonempty (Test m r ρ) :=
        ⟨⟨({(⟨0,hm⟩,⟨0,h⟩)},fun _ => ∅), by simp [zero]⟩⟩
      obtain ⟨b,hb,sound,bd⟩ := scores h ρ law
      obtain ⟨permit,adm,all⟩ := winningHits h width (@Hits m r ρ) b hb sound bd
      let P (j : Fin m) := univ.filter fun e : Occ m r => permit (e.1,j) e.2
      refine ⟨P, ?_, ?_⟩
      · rintro j ⟨i,k⟩ hk ⟨i',l⟩ hl (eq : i = i')
        subst i'
        exact Prod.ext rfl (adm (i,j) k l (mem_filter.mp hk).2 (mem_filter.mp hl).2)
      · intro U
        by_contra! bad
        let a : Test m r ρ := ⟨(U,fun j => U ∩ P j),bad⟩
        obtain ⟨⟨i,j⟩,k,hh,hu,hn⟩ := all a
        exact hn (mem_inter.mpr ⟨hu, mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
    · refine ⟨fun _ => ∅, by simp, fun U => ?_⟩
      have hu := card_le_univ U
      simp [Occ,show r = 0 by omega] at hu
      simp [hu]
  obtain ⟨P,adm,ineq⟩ := perms
  obtain ⟨Q,part,sub,cols⟩ := selectBases univ P M π r rank
    (by simp [Occ]) (fun _ => subset_univ _) (fun U _ => ineq U)
  exact ⟨Q,part,fun j => ⟨(cols j).1,(adm j).mono (sub j),(cols j).2⟩⟩

end RotaRectangular
