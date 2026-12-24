module

public import RotaRectangular.Core
public import RotaRectangular.Packing.Live
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! The square packing problem, with the gap measured in full columns.
The conclusion refers only to the given Mathlib matroid and its rows.
The reduction translates occurrences into those labels. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular

namespace RotaPacking

abbrev Token (n : ℕ) := Fin n × Fin n

variable {n m : ℕ} {α : Type*}

/-- Entries are chosen from their own rows. Row injectivity forbids reuse,
while column injectivity and the basis test enforce a full rainbow basis. -/
def Packing (M : Matroid α) (B : Fin n → Finset α) (m : ℕ) : Prop :=
  ∃ g : Fin n → Fin m → α,
    (∀ i, Function.Injective (g i) ∧ ∀ j, g i j ∈ B i) ∧
    ∀ j, Function.Injective (fun i => g i j) ∧ M.IsBase (Set.range fun i => g i j)

def errorScale (n : ℕ) : ℝ := Real.sqrt (n * Real.log n)

/-- The claim to be established, for matroids on any type in this universe. -/
def PackingTarget.{u} : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type u} (M : Matroid α)
    (B : Fin n → Finset α), M.eRank = n → (∀ i, M.IsBase (B i : Set α)) →
      ∃ m : ℕ, (n : ℝ) - C * errorScale n ≤ m ∧ Packing M B m

/-- Distinct labels are unnecessary at the input to the packing argument.
The pair (row, position) identifies an occurrence. -/
structure Packed (ρ : Fin m → Finset (Token n) → ℕ)
    (Q : Fin m → Finset (Token n)) : Prop where
  disjoint : ∀ j k, j ≠ k → Disjoint (Q j) (Q k)
  one : ∀ j i, ∃! a, (i,a) ∈ Q j
  rank : ∀ j, ρ j (Q j) = n

def RankPacking (n m : ℕ) : Prop :=
  ∀ ρ : Fin m → Finset (Token n) → ℕ, (∀ j, RowRank n n (ρ j)) →
    ∃ Q, Packed ρ Q

/-- This is the finite-rank formulation still requiring the probabilistic
argument. It permits different rank functions in different columns. -/
def RankPackingTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ,
    (n : ℝ) - C * errorScale n ≤ m ∧ RankPacking n m

theorem packed_iff_choices (ρ : Fin m → Finset (Token n) → ℕ) :
    (∃ Q, Packed ρ Q) ↔
    ∃ f : Fin n → Fin m → Fin n, (∀ i, Function.Injective (f i)) ∧
      ∀ j, ρ j (univ.image (fun i => (i,f i j))) = n := by
  constructor
  · rintro ⟨Q,h⟩
    choose f hf using fun i j => h.one j i
    have eq (j : Fin m) : univ.image (fun i => (i,f i j)) = Q j := by
      ext ⟨i,a⟩
      simp only [mem_image, mem_univ, true_and, Prod.mk.injEq, exists_eq_left]
      exact ⟨fun h' => h' ▸ (hf i j).1,fun h' => ((hf i j).2 a h').symm⟩
    refine ⟨f,fun i j k e => ?_,fun j => (congrArg (ρ j) (eq j)).trans (h.rank j)⟩
    by_contra hne
    exact disjoint_left.mp (h.disjoint j k hne) (hf i j).1 (e.symm ▸ (hf i k).1)
  · rintro ⟨f,hf,hr⟩
    let Q (j : Fin m) := univ.image (fun i => (i,f i j))
    have mem (i a : Fin n) (j : Fin m) : (i,a) ∈ Q j ↔ f i j = a := by simp [Q]
    refine ⟨Q,?_,?_,hr⟩
    · intro j k h
      apply disjoint_left.mpr
      rintro ⟨i,a⟩ hj hk
      exact h (hf i (((mem i a j).mp hj).trans ((mem i a k).mp hk).symm))
    · exact fun j i => ⟨f i j,(mem i _ j).mpr rfl,fun a ha => ((mem i a j).mp ha).symm⟩

theorem packing_of_rank (rankPacking : RankPacking n m)
    (hn : 0 < n) (M : Matroid α) (B : Fin n → Finset α)
    (rank : M.eRank = n) (rows : ∀ i, M.IsBase (B i : Set α)) :
    Packing M B m := by
  classical
  have size (i : Fin n) : (B i).card = n := by
    have e := (rows i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard, rank] at e
    exact_mod_cast e
  obtain ⟨π,enum⟩ := enumerateRows B size
  have inj (i : Fin n) : Function.Injective (fun k => π (i,k)) := by
    have eq : univ.image (fun k => π (i,k)) = B i := by
      apply coe_injective
      rw [coe_image,coe_univ,Set.image_univ,enum]
    have h := (card_image_iff (s := univ) (f := fun k => π (i,k))).mp
      (by rw [eq,size,card_univ,Fintype.card_fin])
    exact fun _ _ e => h (mem_univ _) (mem_univ _) e
  have law := rankOfRows M π hn rank (fun i => (enum i).symm ▸ rows i)
  obtain ⟨f,hf,hr⟩ := (packed_iff_choices _).mp
    (rankPacking (fun _ => occRank M π) (fun _ => law))
  let g (i : Fin n) (j : Fin m) := π (i,f i j)
  refine ⟨g,fun i => ⟨(inj i).comp (hf i),fun j => ?_⟩,fun j => ?_⟩
  · change g i j ∈ (B i : Set α)
    rw [← enum]
    exact ⟨f i j,rfl⟩
  let S := Set.range (fun i => g i j)
  have h := occRank_cast M π (univ.image (fun i => (i,f i j)))
  rw [hr, coe_image, coe_univ, Set.image_image, Set.image_univ] at h
  have hrk : M.eRk S = n := h.symm
  have hfin : S.Finite := Set.finite_range _
  have eq : S.encard = n := by
    refine le_antisymm ?_ ((hrk.symm.trans_le (M.eRk_le_encard S)))
    have le := Set.encard_image_le (fun i => g i j) Set.univ
    simpa [S] using le
  have ind := (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr (hrk.trans eq.symm)
  refine ⟨?_,ind.isBase_of_eRk_ge hfin (by rw [rank,hrk])⟩
  have card : (univ.image (fun i => g i j)).card = n := by
    have c := Set.encard_coe_eq_coe_finsetCard (univ.image (fun i => g i j))
    rw [coe_image,coe_univ,Set.image_univ] at c
    exact_mod_cast c.symm.trans eq
  have h' := (card_image_iff (s := univ) (f := fun i => g i j)).mp (by simp [card])
  exact fun _ _ e => h' (mem_univ _) (mem_univ _) e

theorem packing_target_of_rank (h : RankPackingTarget) : PackingTarget := by
  obtain ⟨C,hC,N,hN⟩ := h
  refine ⟨C,hC,max 1 N,fun n hn α M B rank rows => ?_⟩
  obtain ⟨m,hm,pack⟩ := hN n ((le_max_right 1 N).trans hn)
  exact ⟨m,hm,packing_of_rank pack ((le_max_left 1 N).trans hn) M B rank rows⟩

end RotaPacking
