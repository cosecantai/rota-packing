module
public import RotaRectangular.Packing.PrescribedPacking
public import Mathlib.Data.Finset.Sum

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular
namespace RotaPacking.Covering

variable {n m d : ℕ} {ρ : Finset (Token n) → ℕ}

/-- Finite prescribed-row statement at the chosen dimensions. -/
def Placement (n m : ℕ) : Prop :=
  ∀ {E : Type} [DecidableEq E] (B : Fin n → Finset E) (r : Fin m → Finset E → ℕ),
    (∀ i, (B i).card = m) → (∀ j, RankLaw (r j)) → (∀ j i, r j (B i) = m) →
    ∃ g : Fin n → Fin m → E, (∀ i, univ.image (g i) = B i) ∧
      ∀ j, r j (univ.image fun i => g i j) = n

def pad (d : ℕ) (ρ : Finset (Token n) → ℕ) (S : Finset (Token n ⊕ Fin d)) :=
  ρ S.toLeft + S.toRight.card

theorem padLaw (h : RankLaw ρ) : RankLaw (pad d ρ) := by
  constructor
  · intro S
    exact (Nat.add_le_add_right (h.bound _) _).trans_eq card_toLeft_add_card_toRight
  · intro S T sub
    exact Nat.add_le_add (h.mono (toLeft_subset_toLeft sub))
      (card_le_card (toRight_subset_toRight sub))
  · intro S T
    simp only [pad,toLeft_inter,toLeft_union,toRight_inter,toRight_union]
    have := h.sub S.toLeft T.toLeft
    have := card_union_add_card_inter S.toRight T.toRight
    omega

/-- Complete a partial transversal, keeping every already selected occurrence. -/
theorem extend (h : RowRank n n ρ) (I : Finset (Fin n)) (f : Fin n → Fin n)
    (ind : ρ (I.image fun i => (i,f i)) = I.card) :
    ∃ g : Fin n → Fin n, (∀ i ∈ I, g i = f i) ∧
      ρ (univ.image fun i => (i,g i)) = n := by
  by_cases all : I = univ
  · subst I
    exact ⟨f,fun _ _ => rfl,by simpa using ind⟩
  obtain ⟨i,_,hi⟩ := exists_of_ssubset (ssubset_univ_iff.mpr all)
  let S := I.image fun i => (i,f i)
  have sz : I.card < n := by simpa using card_lt_card (ssubset_univ_iff.mpr all)
  have step : ∃ a : Fin n, ρ (insert (i,a) S) ≠ ρ S := by
    by_contra! bad
    have sub := h.mono (show univ.image (fun k : Fin n => (i,k)) ⊆
        univ.image (fun k : Fin n => (i,k)) ∪ S from subset_union_left)
    rw [h.rows, span_union h.toRankLaw (by
      intro x hx
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact bad k)] at sub
    exact sz.not_ge (sub.trans_eq ind)
  obtain ⟨a,ne⟩ := step
  let f' := Function.update f i a
  have same (j) (hj : j ∈ I) : f' j = f j :=
    Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ hj)) _ _
  have up : ρ ((insert i I).image fun j => (j,f' j)) = (insert i I).card := by
    have eq : I.image (fun j => (j,f' j)) = S :=
      image_congr fun j hj => by rw [same j hj]
    rw [image_insert,eq,card_insert_of_notMem hi,show f' i = a by simp [f']]
    have lt := (h.mono (subset_insert (i,a) S)).lt_of_ne ne.symm
    have bound := h.bound (insert (i,a) S)
    have := card_insert_le (i,a) S
    have le : S.card ≤ I.card := card_image_le
    change ρ S = I.card at ind
    omega
  obtain ⟨g,keep,rank⟩ := extend h (insert i I) f' up
  exact ⟨g,fun j hj => (keep j (mem_insert_of_mem hj)).trans (same j hj),rank⟩
termination_by n - I.card
decreasing_by rw [card_insert_of_notMem hi]; omega

/-- Discard the dummy directions and complete each column independently. -/
theorem rankCover (place : Placement n m) (hn : 0 < n) (le : n ≤ m)
    (r : Fin m → Finset (Token n) → ℕ) (law : ∀ j, RowRank n n (r j)) :
    ∃ f : Fin m → Fin n → Fin n, (∀ i a, ∃ j, f j i = a) ∧
      ∀ j, r j (univ.image fun i => (i,f j i)) = n := by
  let B (i : Fin n) := (univ.image (fun k : Fin n => (i,k))).disjSum
    (univ : Finset (Fin (m-n)))
  have sz (i) : (B i).card = m := by
    simp only [B,card_disjSum,card_image_of_injective _ (show Function.Injective
      (fun k : Fin n => (i,k)) from fun _ _ h => (Prod.mk.inj h).2),
      card_univ,Fintype.card_fin]
    omega
  obtain ⟨g,rows,cols⟩ := place B (fun j => pad (m-n) (r j)) sz
    (fun j => padLaw (law j).toRankLaw)
    (fun j i => by simp [pad,B,(law j).rows,Nat.add_sub_of_le le])
  let S (j) := univ.image fun i => g i j
  let I (j) := univ.filter fun i => (g i j).isLeft
  let f (j) (i) := Sum.elim Prod.snd (fun _ => (⟨0,hn⟩ : Fin n)) (g i j)
  have hit (i : Fin n) (j : Fin m) (x : Token n) (eq : g i j = Sum.inl x) :
      i ∈ I j ∧ (i,f j i) = x := by
    have mem : Sum.inl x ∈ B i := by rw [← rows,← eq]; exact mem_image_of_mem _ (mem_univ j)
    obtain ⟨a,_,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp mem)
    simp [I,eq,f]
  have ind (j) : r j ((I j).image fun i => (i,f j i)) = (I j).card := by
    have eq : (I j).image (fun i => (i,f j i)) = (S j).toLeft := by
      ext x
      rw [mem_toLeft]
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        refine mem_image.mpr ⟨i,mem_univ _,?_⟩
        cases e : g i j with
        | inl y => rw [(hit i j y e).2]
        | inr y => simp [I,e] at hi
      · intro hx
        obtain ⟨i,_,hi⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨i,hit i j x hi⟩
    have card := congrArg Finset.card eq
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at card
    have full : r j (S j).toLeft + (S j).toRight.card = n := cols j
    have sub : (S j).card ≤ n := card_image_le.trans (by simp)
    have add : (S j).toLeft.card + (S j).toRight.card = (S j).card :=
      card_toLeft_add_card_toRight
    have := (law j).bound (S j).toLeft
    rw [eq,card]
    omega
  choose F keep full using fun j => extend (law j) (I j) (f j) (ind j)
  refine ⟨F,fun i a => ?_,full⟩
  have mem : Sum.inl (i,a) ∈ univ.image (g i) := by rw [rows]; simp [B]
  obtain ⟨j,_,eq⟩ := mem_image.mp mem
  obtain ⟨hi,hf⟩ := hit i j (i,a) eq
  exact ⟨j,(keep j i hi).trans (Prod.mk.inj hf).2⟩

/-- Covering by padding, for arbitrary prescribed column matroids. -/
theorem ofPlacement (place : Placement n m) (hn : 0 < n) (le : n ≤ m)
    {α : Type*} (M : Fin m → Matroid α) (B : Fin n → Set α)
    (rank : ∀ j, (M j).eRank = n) (rows : ∀ j i, (M j).IsBase (B i)) :
    ∃ g : Fin n → Fin m → α, (∀ i, Set.range (g i) = B i) ∧
      ∀ j, Function.Injective (fun i => g i j) ∧
        (M j).IsBase (Set.range fun i => g i j) := by
  classical
  let j₀ : Fin m := ⟨0,hn.trans_le le⟩
  have size (i : Fin n) : (B i).encard = n := (rows j₀ i).encard_eq_eRank.trans (rank j₀)
  have fin (i : Fin n) : (B i).Finite := Set.finite_of_encard_eq_coe (size i)
  have card (i : Fin n) : (fin i).toFinset.card = n := by
    have c := Set.encard_coe_eq_coe_finsetCard (fin i).toFinset
    rw [Set.Finite.coe_toFinset,size] at c
    exact_mod_cast c.symm
  obtain ⟨π,enum⟩ := enumerateRows (fun i => (fin i).toFinset) card
  have eq (i : Fin n) : Set.range (fun k => π (i,k)) = B i := by simpa using enum i
  have laws (j : Fin m) := rankOfRows (M j) π hn (rank j) (fun i => (eq i).symm ▸ rows j i)
  obtain ⟨f,cover,full⟩ := rankCover place hn le (fun j => occRank (M j) π) laws
  refine ⟨fun i j => π (i,f j i),fun i => ?_,fun j => full_column (M j) π (rank j) (f j) (full j)⟩
  rw [← eq]
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨f j i,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨j,hj⟩ := cover i a
    exact ⟨j,by simp [hj]⟩

end RotaPacking.Covering
