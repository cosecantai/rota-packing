module

public import RotaRectangular.Packing.Instantiate

/-! Square-root packing of full transversal bases.

Disjointness is on occurrences (row, element). A ground-set element
can be present in more than one of the input rows. In the same
output column its labels must be distinct. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Design

namespace RotaPacking

/-- The underlying rank functions may differ from column to column. -/
theorem square_root_rank : RankPackingTarget := by
  obtain ⟨N,hN⟩ := sufficiently_large
  refine ⟨5*(a*F),by linarith [multiplier_one],max N ⌈Real.exp 1⌉₊,fun n hn => ?_⟩
  obtain ⟨big,log⟩ := max_le_iff.mp hn
  obtain ⟨s⟩ := hN n big
  exact ⟨width (a*F) n,width_lower multiplier_one log,s.packed⟩

/-- Finite-set input version. -/
theorem square_root_packing : PackingTarget :=
  packing_target_of_rank square_root_rank

universe u

/-- A rank-n matroid with n given bases admits at least
n - C √(n log n) pairwise occurrence-disjoint full rainbow bases.
The constant and the threshold are independent of the matroid. -/
theorem rainbow_basis_packing :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type u} (M : Matroid α)
      (B : Fin n → Set α), M.eRank = n → (∀ i, M.IsBase (B i)) →
      ∃ m : ℕ, (n:ℝ) - C * Real.sqrt (n * Real.log n) ≤ m ∧
        ∃ g : Fin n → Fin m → α,
          (∀ i, Function.Injective (g i) ∧ ∀ j, g i j ∈ B i) ∧
          ∀ j, Function.Injective (fun i => g i j) ∧ M.IsBase (Set.range fun i => g i j) := by
  classical
  obtain ⟨C,hC,N,hN⟩ := square_root_packing.{u}
  refine ⟨C,hC,N,fun n hn α M B rank rows => ?_⟩
  have fin (i : Fin n) : (B i).Finite := Set.finite_of_encard_eq_coe
    ((rows i).encard_eq_eRank.trans rank)
  obtain ⟨m,hm,g,hr,hcol⟩ := hN n hn M (fun i => (fin i).toFinset) rank
    (fun i => by simpa using rows i)
  exact ⟨m,hm,g,fun i => ⟨(hr i).1,fun j => by simpa using (hr i).2 j⟩,hcol⟩

end RotaPacking
