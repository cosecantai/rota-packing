module

public import RotaRectangular.Packing.Target
public import RotaRectangular.Packing.Early

/-! Assembling the main, late and early rows of a column.
Occurrence identity is retained through every union. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular

namespace RotaPacking

variable {n m : ℕ} {U V : Finset (Token n)} {S T : Finset (Fin n)}
  {ρ : Finset (Token n) → ℕ}

/-- A column covers precisely the rows in S and uses each of them once. -/
structure Covers (U : Finset (Token n)) (S : Finset (Fin n)) : Prop where
  rows : ∀ e ∈ U, e.1 ∈ S
  one : ∀ i ∈ S, ∃! e, e ∈ U ∧ e.1 = i

theorem Covers.inj (h : Covers U S) : Set.InjOn Prod.fst (U : Set (Token n)) := by
  intro e he f hf eq
  exact (h.one _ (h.rows e he)).unique ⟨he,rfl⟩ ⟨hf,eq.symm⟩

theorem Covers.card (h : Covers U S) : U.card = S.card := by
  have im : U.image Prod.fst = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      exact h.rows _ he
    · intro hi
      obtain ⟨e,he,_⟩ := h.one i hi
      exact mem_image.mpr ⟨e,he⟩
  rw [← card_image_iff.mpr h.inj,im]

theorem Covers.union (a : Covers U S) (b : Covers V T) (dis : Disjoint S T) :
    Covers (U ∪ V) (S ∪ T) := by
  have inj : Set.InjOn Prod.fst (↑(U ∪ V) : Set (Token n)) := by
    intro e he f hf eq
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact a.inj he hf eq
    · exact (disjoint_left.mp dis (a.rows _ he) (eq.symm ▸ b.rows _ hf)).elim
    · exact (disjoint_left.mp dis (a.rows _ hf) (eq ▸ b.rows _ he)).elim
    · exact b.inj he hf eq
  constructor
  · intro e he
    exact mem_union.mpr ((mem_union.mp he).imp (a.rows e) (b.rows e))
  · intro i hi
    have ex : ∃ e ∈ U ∪ V, e.1 = i := by
      rcases mem_union.mp hi with hs|ht
      · obtain ⟨e,⟨he,eq⟩,_⟩ := a.one _ hs
        exact ⟨e,mem_union_left _ he,eq⟩
      · obtain ⟨e,⟨he,eq⟩,_⟩ := b.one _ ht
        exact ⟨e,mem_union_right _ he,eq⟩
    obtain ⟨e,he,eq⟩ := ex
    exact ⟨e,⟨he,eq⟩,fun f hf => inj hf.1 he (hf.2.trans eq.symm)⟩

theorem Covers.complete (h : Covers U univ) (i : Fin n) :
    ∃! a, (i,a) ∈ U := by
  obtain ⟨⟨l,a⟩,⟨ha,eq⟩,u⟩ := h.one i (mem_univ _)
  change l = i at eq
  subst l
  exact ⟨a,ha,fun b hb => congrArg Prod.snd (u (i,b) ⟨hb,rfl⟩)⟩

theorem covers_of_rep {A : ↥S → Finset (Token n)}
    (row : ∀ i, ∀ e ∈ A i, e.1 = i.val) (h : Rep ρ A U) : Covers U S := by
  have locate (e : Token n) (he : e ∈ U) : ∃ i : ↥S, e ∈ A i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (h.sub he)
    exact ⟨i,hi⟩
  constructor
  · intro e he
    obtain ⟨i,hi⟩ := locate e he
    rw [row _ _ hi]
    exact i.property
  · intro i hi
    let a : ↥S := ⟨i,hi⟩
    obtain ⟨e,eq⟩ := card_eq_one.mp (h.one a)
    have he : e ∈ A a ∩ U := eq.symm ▸ mem_singleton_self _
    obtain ⟨ha,hu⟩ := mem_inter.mp he
    refine ⟨e,⟨hu,row _ _ ha⟩,fun f hf => ?_⟩
    obtain ⟨b,hb⟩ := locate f hf.1
    have be : b = a := Subtype.ext ((row b f hb).symm.trans hf.2)
    subst b
    exact mem_singleton.mp (eq ▸ (mem_inter.mpr ⟨hb,hf.1⟩ : f ∈ A a ∩ U))

/-- The graph condition that remains after sampling the late proposals. -/
def holes (late : Fin m → Finset (Fin n)) (i : Fin n) :=
  univ.filter fun j => i ∈ late j

def neighbors (P : Fin m → Finset (Token n)) (i : Fin n) (j : Fin m) :=
  (P j).filter fun e => e.1 = i

def LateHall (late : Fin m → Finset (Fin n)) (P : Fin m → Finset (Token n)) :=
  ∀ i, ∀ S : Finset ↥(holes late i),
    S.card ≤ (S.biUnion fun j => neighbors P i j.val).card

/-- Match independently in each late row. The temporary contraction
already certified the whole pool, so any such matching is admissible. -/
theorem late_matching {late : Fin m → Finset (Fin n)}
    {P : Fin m → Finset (Token n)} (hall : LateHall late P) :
    ∃ Y : Fin m → Finset (Token n), (∀ j, Y j ⊆ P j) ∧
      (∀ j, Covers (Y j) (late j)) ∧ ∀ j l, j ≠ l → Disjoint (Y j) (Y l) := by
  classical
  choose f inj ok using fun i => (all_card_le_biUnion_card_iff_existsInjective'
    (fun j : ↥(holes late i) => neighbors P i j.val)).mp (hall i)
  let pick (j : Fin m) (i : ↥(late j)) :=
    f i.val ⟨j,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
  have mem (j : Fin m) (i : ↥(late j)) : pick j i ∈ P j ∧ (pick j i).1 = i.val :=
    mem_filter.mp (ok i.val ⟨j,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩)
  let Y (j : Fin m) := univ.image (pick j)
  have loc (j : Fin m) (e : Token n) (he : e ∈ Y j) :
      ∃ i : ↥(late j), pick j i = e := by
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact ⟨i,hi⟩
  refine ⟨Y,fun j e he => ?_,fun j => ?_,fun j l hn => ?_⟩
  · obtain ⟨i,rfl⟩ := loc j e he
    exact (mem j i).1
  · constructor
    · intro e he
      obtain ⟨i,rfl⟩ := loc j e he
      rw [(mem j i).2]
      exact i.property
    · intro i hi
      let a : ↥(late j) := ⟨i,hi⟩
      refine ⟨pick j a,⟨mem_image_of_mem _ (mem_univ a),(mem j a).2⟩,fun e he => ?_⟩
      obtain ⟨b,rfl⟩ := loc j e he.1
      exact congrArg (pick j) (Subtype.ext (((mem j b).2).symm.trans he.2))
  · apply disjoint_left.mpr
    intro e he he'
    obtain ⟨⟨i,hi⟩,rfl⟩ := loc j e he
    obtain ⟨⟨i',hi'⟩,eq⟩ := loc l _ he'
    have same : i' = i := (mem l ⟨i',hi'⟩).2.symm.trans
      ((congrArg Prod.fst eq).trans (mem j ⟨i,hi⟩).2)
    subst i'
    unfold pick at eq
    exact hn (congrArg Subtype.val (inj i eq.symm))

end RotaPacking
