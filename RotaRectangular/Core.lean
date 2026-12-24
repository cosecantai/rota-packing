module
public import RotaRectangular.Partition

/-! Restoring a common independent set after contraction. -/
@[expose] public section
noncomputable section
open Finset
namespace RotaRectangular

variable {α : Type*} {n r : ℕ}

def Grid (M : Matroid α) (B : Fin n → Finset α) : Prop :=
  ∃ g : Fin n → Fin n → α, (∀ i, Function.Injective (g i) ∧ Set.range (g i) = ↑(B i)) ∧
    ∀ j, Function.Injective (fun i => g i j) ∧ M.IsBase (Set.range fun i => g i j)

private theorem card_range {f : Fin n → α} {B : Finset α}
    (eq : Set.range f = ↑B) (size : B.card = n) : Function.Injective f := by
  classical
  have himg : univ.image f = B := by
    apply coe_injective
    rw [coe_image,coe_univ,Set.image_univ,eq]
  have hi := (card_image_iff (f := f) (s := univ)).mp (by simp [himg,size])
  exact fun a b h => hi (mem_univ a) (mem_univ b) h

private theorem fill {M : Matroid α} (π : Occ n r → α) (Q : Fin n → Finset (Occ n r))
    (hq : Rainbow M π Q) (K : Finset α) (size : r + K.card = n) :
    ∃ g : Fin n → Fin n → α,
      (∀ i, Set.range (g i) = (Set.range fun k => π (i,k)) ∪ ↑K) ∧
      ∀ j, Set.range (fun i => g i j) = (π '' (Q j : Set (Occ n r))) ∪ ↑K := by
  classical
  choose dest hd using (fun e => hq.1.2 e (mem_univ _))
  have occ (e : Occ n r) (j : Fin n) : dest e = j ↔ e ∈ Q j :=
    ⟨fun h => h ▸ (hd e).1,fun h => ((hd e).2 j h).symm⟩
  let row (i : Fin n) (k : Fin r) := dest (i,k)
  have inj (i : Fin n) : Function.Injective (row i) := by
    intro k l h
    exact congrArg Prod.snd ((hq.2 (row i l)).2.1
      ((occ _ _).mp h) (hd (i,l)).1 rfl)
  let A (i : Fin n) := (univ.image (row i))ᶜ
  have ar (i : Fin n) : (A i).card = K.card := by
    unfold A
    rw [card_compl,card_image_of_injective _ (inj i),
      card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  have ac (j : Fin n) : (univ.filter (fun i => j ∈ A i)).card = K.card := by
    have eq : univ.filter (fun i => j ∈ A i) = ((Q j).image Prod.fst)ᶜ := by
      ext i
      simp [A,row,occ, Prod.exists, and_comm]
    rw [eq,card_compl,card_image_iff.mpr (hq.2 j).2.1, (hq.2 j).1,Fintype.card_fin]
    omega
  obtain ⟨f,free,cover⟩ := completeCommonCells A rfl K.card ar ac
  let eK := Fintype.equivFinOfCardEq (α := ↥K) (Fintype.card_coe K)
  let common (k : Fin K.card) := (eK.symm k).val
  have full : ∀ i j, (∃ k, row i k = j) ∨ (∃ k, f k i = j) := by
    intro i j
    by_cases h : j ∈ A i
    · exact Or.inr (cover i j h).exists
    · simpa [A] using (Or.inl h : j ∉ A i ∨ ∃ k, f k i = j)
  have cell (i j : Fin n) : ∃ a : α, (∀ k, row i k = j → a = π (i,k)) ∧
      (∀ k, f k i = j → a = common k) := by
    rcases full i j with ⟨k,rfl⟩|⟨k,rfl⟩
    · refine ⟨π (i,k),fun l h => by rw [inj i h],fun l h => ?_⟩
      exact False.elim (mem_compl.mp (free l i) (mem_image.mpr ⟨k,mem_univ _,h.symm⟩))
    · refine ⟨common k,fun l h => ?_,fun l h => ?_⟩
      · exact False.elim (mem_compl.mp (free k i) (mem_image.mpr ⟨l,mem_univ _,h⟩))
      · rw [(cover i (f k i) (free k i)).unique h (show f k i = f k i from rfl)]
  choose g hg using cell
  have fromK (a : α) (ha : a ∈ K) : ∃ k, common k = a := ⟨eK ⟨a,ha⟩,by simp [common]⟩
  refine ⟨g,fun i => Set.Subset.antisymm ?_ ?_,fun j => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨j,rfl⟩
    rcases full i j with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact Or.inl ⟨k,((hg _ _).1 k rfl).symm⟩
    · rw [(hg _ _).2 k rfl]
      exact Or.inr (eK.symm k).property
  · rintro a (⟨k,rfl⟩|h)
    · exact ⟨_,(hg i (row i k)).1 k rfl⟩
    obtain ⟨k,rfl⟩ := fromK a h
    exact ⟨_,(hg i (f k i)).2 k rfl⟩
  · rintro _ ⟨i,rfl⟩
    rcases full i j with ⟨k,h⟩|⟨k,h⟩
    · exact Or.inl ⟨(i,k),(occ _ _).mp h,((hg _ _).1 k h).symm⟩
    · dsimp only
      rw [(hg _ _).2 k h]
      exact Or.inr (eK.symm k).property
  · rintro a (⟨⟨i,k⟩,h,rfl⟩|h)
    · exact ⟨i,(hg _ _).1 k ((occ _ _).mpr h)⟩
    obtain ⟨k,rfl⟩ := fromK a h
    exact ⟨(f k).symm j,(hg _ _).2 k ((f k).apply_symm_apply _)⟩

/-- Enumerate a family of bases with a fixed input width. -/
theorem enumerateRows (B : Fin n → Finset α) (size : ∀ i, (B i).card = r) :
    ∃ π : Occ n r → α, ∀ i, Set.range (fun k => π (i,k)) = (B i : Set α) := by
  let e (i : Fin n) := Fintype.equivFinOfCardEq (α := ↥(B i)) ((Fintype.card_coe _).trans (size i))
  refine ⟨fun z => ((e z.1).symm z.2).val, fun i => ?_⟩
  ext a
  exact ⟨fun ⟨k,hk⟩ => hk ▸ ((e i).symm k).property,
    fun ha => ⟨e i ⟨a,ha⟩, by simp⟩⟩

/-- The contraction, lifting and matching reduction of the common-core corollary. -/
theorem coreOfScores (M : Matroid α) (B : Fin n → Finset α) (K : Finset α)
    (base : ∀ i, M.IsBase (B i : Set α)) (size : ∀ i, (B i).card = n)
    (common : ∀ i, K ⊆ B i) (count : r + K.card = n) (width : 36*r ≤ n)
    (scores : 0 < r → AnalyticStep n r) : Grid M B := by
  classical
  by_cases hn : 0 < n
  · let zero : Fin n := ⟨0,hn⟩
    have ind : M.Indep (K : Set α) := (base zero).indep.subset (common _)
    let N := M.contract (K : Set α)
    let R (i : Fin n) := B i \ K
    have card (i : Fin n) : (R i).card = r := by
      have h := card_sdiff_add_card_eq_card (common i)
      rw [size] at h
      exact Nat.add_right_cancel (h.trans count.symm)
    have restore (i : Fin n) : (R i : Set α) ∪ ↑K = ↑(B i) := by
      rw [← coe_union,sdiff_union_of_subset (common i)]
    have contract (i : Fin n) : N.IsBase (R i : Set α) :=
      ind.contract_isBase_iff.mpr ⟨by rw [restore]; exact base i,
        by rw [show (R i : Set α) = (B i : Set α) \ ↑K from coe_sdiff _ _]; exact Set.disjoint_sdiff_left⟩
    have rank := (contract zero).encard_eq_eRank.symm
    rw [Set.encard_coe_eq_coe_finsetCard,card] at rank
    obtain ⟨π,enum⟩ := enumerateRows R card
    obtain ⟨Q,hQ⟩ := rectangularOfScores N π hn width rank
      (by intro i; rw [enum]; exact contract i) scores
    obtain ⟨g,row,col⟩ := fill π Q hQ K count
    refine ⟨g,fun i => ?_,fun j => ?_⟩
    · have eq := (row i).trans ((congrArg (· ∪ (K : Set α)) (enum i)).trans (restore i))
      exact ⟨card_range eq (size _),eq⟩
    · have bb := (ind.contract_isBase_iff.mp (hQ.2 j).2.2.2).1
      rw [← col j] at bb
      have e := bb.encard_eq_encard_of_isBase (base zero)
      rw [Set.encard_coe_eq_coe_finsetCard,size] at e
      have gfin := Set.finite_range (fun i => g i j)
      have aeq := gfin.coe_toFinset
      have ae := Set.encard_coe_eq_coe_finsetCard gfin.toFinset
      rw [aeq,e] at ae
      exact ⟨card_range aeq.symm (by exact_mod_cast ae.symm),bb⟩
  · have : IsEmpty (Fin n) := ⟨fun i => hn (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i,fun j => isEmptyElim j⟩

end RotaRectangular
