module

public import RotaRectangular.Packing.SquareRoot

/-! The same proof permits a prescribed matroid for each column. A
shorter list of column matroids can be padded by repetition. No
disjointness between the input bases is assumed. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular

namespace RotaPacking

variable {n m k : ℕ} {α : Type*}

/-- Any smaller number of prescribed columns also works. -/
theorem RankPacking.down (h : RankPacking n m) (le : k ≤ m) : RankPacking n k := by
  intro ρ laws
  by_cases e : k = 0
  · subst k
    exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  let ext : Fin m → Fin k := fun j =>
    if p : j.val < k then ⟨j.val,p⟩ else ⟨0,Nat.pos_of_ne_zero e⟩
  have left (j : Fin k) : ext (Fin.castLE le j) = j := by simp [ext,j.isLt]
  obtain ⟨Q,ok⟩ := h (fun j => ρ (ext j)) (fun j => laws _)
  refine ⟨fun j => Q (Fin.castLE le j),fun i j ne => ?_,fun j => ok.one _,fun j => ?_⟩
  · exact ok.disjoint _ _ (fun h' => ne (by simpa [left] using congrArg ext h'))
  · simpa only [left] using ok.rank (Fin.castLE le j)

/-- Full rank of the selected occurrences supplies both distinct
labels and a base, in the matroid prescribed for this column. -/
theorem full_column (M : Matroid α) (π : Token n → α) (rank : M.eRank = n)
    (f : Fin n → Fin n) (h : occRank M π (univ.image (fun i => (i,f i))) = n) :
    Function.Injective (fun i => π (i,f i)) ∧ M.IsBase (Set.range fun i => π (i,f i)) := by
  classical
  let S := Set.range fun i => π (i,f i)
  have t := occRank_cast M π (univ.image (fun i => (i,f i)))
  rw [h,coe_image,coe_univ,Set.image_image,Set.image_univ] at t
  have hrk : M.eRk S = n := t.symm
  have hfin : S.Finite := Set.finite_range _
  have eq : S.encard = n := by
    refine le_antisymm ?_ (hrk.symm.trans_le (M.eRk_le_encard S))
    simpa [S] using Set.encard_image_le (fun i => π (i,f i)) Set.univ
  have ind := (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr (hrk.trans eq.symm)
  refine ⟨?_,ind.isBase_of_eRk_ge hfin (by rw [rank,hrk])⟩
  have card : (univ.image (fun i => π (i,f i))).card = n := by
    have c := Set.encard_coe_eq_coe_finsetCard (univ.image (fun i => π (i,f i)))
    rw [coe_image,coe_univ,Set.image_univ] at c
    exact_mod_cast c.symm.trans eq
  have inj := (card_image_iff (s:=univ) (f:=fun i => π (i,f i))).mp (by simp [card])
  exact fun _ _ e => inj (mem_univ _) (mem_univ _) e

theorem distinct_columns (h : RankPacking n m) (hn : 0 < n)
    (M : Fin m → Matroid α) (B : Fin n → Set α)
    (rank : ∀ j, (M j).eRank = n) (rows : ∀ j i, (M j).IsBase (B i)) :
    ∃ g : Fin n → Fin m → α,
      (∀ i, Function.Injective (g i) ∧ ∀ j, g i j ∈ B i) ∧
      ∀ j, Function.Injective (fun i => g i j) ∧
        (M j).IsBase (Set.range fun i => g i j) := by
  classical
  by_cases e : m = 0
  · subst m
    exact ⟨fun _ => Fin.elim0,fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
      fun j => Fin.elim0 j⟩
  let j₀ : Fin m := ⟨0,Nat.pos_of_ne_zero e⟩
  have size (i : Fin n) : (B i).encard = n := (rows j₀ i).encard_eq_eRank.trans (rank j₀)
  have fin (i : Fin n) : (B i).Finite := Set.finite_of_encard_eq_coe (size i)
  have card (i : Fin n) : (fin i).toFinset.card = n := by
    have c := Set.encard_coe_eq_coe_finsetCard (fin i).toFinset
    rw [Set.Finite.coe_toFinset,size] at c
    exact_mod_cast c.symm
  obtain ⟨π,enum⟩ := enumerateRows (fun i => (fin i).toFinset) card
  have eq (i : Fin n) : Set.range (fun k => π (i,k)) = B i := by simpa using enum i
  have inj (i : Fin n) : Function.Injective (fun k => π (i,k)) := by
    have fi : univ.image (fun k => π (i,k)) = (fin i).toFinset := by
      apply coe_injective
      rw [coe_image,coe_univ,Set.image_univ,enum]
    have t := (card_image_iff (s:=univ) (f:=fun k => π (i,k))).mp
      (by rw [fi,card,card_univ,Fintype.card_fin])
    exact fun _ _ e => t (mem_univ _) (mem_univ _) e
  have law (j : Fin m) := rankOfRows (M j) π hn (rank j) (fun i => (eq i).symm ▸ rows j i)
  obtain ⟨f,hf,hr⟩ := (packed_iff_choices _).mp (h (fun j => occRank (M j) π) law)
  refine ⟨fun i j => π (i,f i j),fun i => ⟨(inj i).comp (hf i),fun j => ?_⟩,
    fun j => full_column (M j) π (rank j) (fun i => f i j) (hr j)⟩
  rw [← eq]
  exact ⟨f i j,rfl⟩

universe u

/-- Pick the width before any input matroids are specified. The last
condition expresses disjointness as disjoint sets of row-label pairs. -/
theorem uniform_basis_packing :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ m : ℕ, (n:ℝ) - C * Real.sqrt (n * Real.log n) ≤ m ∧ (n:ℝ)/2 ≤ m ∧ m ≤ n ∧
      ∀ k ≤ m, ∀ {α : Type u} (M : Fin k → Matroid α) (B : Fin n → Set α),
      (∀ j, (M j).eRank = n) → (∀ j i, (M j).IsBase (B i)) →
      ∃ g : Fin n → Fin k → α,
        (∀ i, Function.Injective (g i) ∧ ∀ j, g i j ∈ B i) ∧
        (∀ j, Function.Injective (fun i => g i j) ∧
          (M j).IsBase (Set.range fun i => g i j)) ∧
        ∀ j l, j ≠ l → Disjoint (Set.range fun i => (i,g i j))
          (Set.range fun i => (i,g i l)) := by
  obtain ⟨N,hN⟩ := Design.sufficiently_large
  refine ⟨5*(Design.a*Design.F),by linarith [Design.multiplier_one],
    max N ⌈Real.exp 1⌉₊,fun n hn => ?_⟩
  obtain ⟨big,log⟩ := max_le_iff.mp hn
  obtain ⟨s⟩ := hN n big
  refine ⟨s.m,width_lower Design.multiplier_one log,s.m_large,s.m_small,
    fun k hk α M B rank rows => ?_⟩
  obtain ⟨g,hr,hcol⟩ := distinct_columns (s.packed.down hk)
    (by have := s.n2;omega) M B rank rows
  refine ⟨g,hr,hcol,fun j l ne => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨i,rfl⟩ ⟨o,h⟩
  obtain ⟨rfl,e⟩ := Prod.mk.inj h
  exact ne ((hr o).1 e.symm)

/-- For every sufficiently large n, every prescribed number of
columns up to n - C √(n log n) can be packed. Each column may have
a different rank-n matroid, provided each input row is a basis in
every column matroid. -/
theorem prescribed_basis_packing :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m:ℝ) ≤ (n:ℝ) - C * Real.sqrt (n * Real.log n) →
      ∀ {α : Type u} (M : Fin m → Matroid α) (B : Fin n → Set α),
      (∀ j, (M j).eRank = n) → (∀ j i, (M j).IsBase (B i)) →
      ∃ g : Fin n → Fin m → α,
        (∀ i, Function.Injective (g i) ∧ ∀ j, g i j ∈ B i) ∧
        ∀ j, Function.Injective (fun i => g i j) ∧
          (M j).IsBase (Set.range fun i => g i j) := by
  obtain ⟨C,hC,N,hN⟩ := square_root_rank
  refine ⟨C,hC,max 1 N,fun n hn m hm α M B rank rows => ?_⟩
  obtain ⟨k,hk,pack⟩ := hN n ((le_max_right 1 N).trans hn)
  have le : m ≤ k := Nat.cast_le.mp (hm.trans hk)
  exact distinct_columns (pack.down le) ((le_max_left 1 N).trans hn) M B rank rows

end RotaPacking
