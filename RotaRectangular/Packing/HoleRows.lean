module

public import RotaRectangular.Packing.ColumnTrace
public import RotaRectangular.Packing.SharedMarks
public import RotaRectangular.Packing.EarlyBudget

/-! Early and late holes as actual families of row occurrences.
For each column the early live lists are disjoint bases in the
residual rank on the entire early ground set. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Main.Local RotaPacking.Column
open RotaAllocation

namespace RotaPacking.Late

variable {n m R : ℕ} {p : Run n m} {a : Log n m} {I : Finset (Fin n)}
  {A : Pattern n m} {j l : Fin m} {i : Fin n} {e : Token n}

def early (A : Pattern n m) (I : Finset (Fin n)) (j : Fin m) := I.filter (fun i => j ∈ holesAt A i)
def late (A : Pattern n m) (I : Finset (Fin n)) (j : Fin m) := early A Iᶜ j

@[simp] theorem mem_early : i ∈ early A I j ↔ i ∈ I ∧ j ∈ holesAt A i := mem_filter

@[simp] theorem mem_late : i ∈ late A I j ↔ i ∉ I ∧ j ∈ holesAt A i := by
  simp [late]

theorem separate (A : Pattern n m) (I : Finset (Fin n)) (j l : Fin m) :
    Disjoint (early A I j) (late A I l) :=
  disjoint_left.mpr fun _ h g => (mem_late.mp g).1 (mem_early.mp h).1

theorem active_eq (A : Pattern n m) (I : Finset (Fin n)) (j : Fin m) :
    (late A I j ∪ early A I j)ᶜ = activeRows A j := by
  ext i
  simp only [mem_compl,mem_union,mem_early,mem_late,activeRows,mem_filter,mem_univ,true_and,
    holesAt,mem_compl]
  tauto

theorem degree_card (A : Pattern n m) (j : Fin m) :
    degree A n j = n - (activeRows A j).card := by
  unfold degree
  congr 1
  apply Eq.symm
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ eq => Fin.ext eq) ?_
  · exact fun i hi => mem_filter.mpr ⟨mem_range.mpr i.isLt,i.isLt,(mem_filter.mp hi).2⟩
  · intro t ht
    obtain ⟨valid,hit⟩ := (mem_filter.mp ht).2
    exact ⟨⟨t,valid⟩,mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩

theorem degree_holes (A : Pattern n m) (I : Finset (Fin n)) (j : Fin m) :
    degree A n j = (early A I j).card + (late A I j).card := by
  rw [degree_card,← card_union_of_disjoint (separate A I j j),union_comm]
  have eq := card_add_card_compl (late A I j ∪ early A I j)
  rw [active_eq,Fintype.card_fin] at eq
  omega

def ground (A : Pattern n m) (I : Finset (Fin n)) (j : Fin m) : Finset (Token n) :=
  univ.filter (fun e => e.1 ∈ early A I j)

def bases (p : Run n m) (I : Finset (Fin n)) (a : Log n m)
    (j : Fin m) (i : ↥(early p.A I j)) := (p.board a n j).lists i.val

def markedBases (p : Run n m) (I : Finset (Fin n)) (a : Log n m) :=
  markedRows (bases p I a) (frameMarks a)

@[simp] theorem mem_ground : e ∈ ground A I j ↔ e.1 ∈ early A I j := by simp [ground]

theorem live_early (I : Finset (Fin n)) (v : Valid (p.ρ j) (p.board a n j) R) :
    LiveFamily ((stage p a).rank j) (ground p.A I j) R (bases p I a j) := by
  refine ⟨residual_law v.law _,?_,?_,?_,?_⟩
  · intro i l ne
    exact disjoint_left.mpr fun _ hi hl =>
      ne (Subtype.ext ((mem_list.mp hi).1.symm.trans (mem_list.mp hl).1))
  · intro i e he
    rw [mem_ground,(mem_list.mp he).1]
    exact i.property
  · intro i
    rw [bases,list_card,v.size]
  · intro i
    exact v.basis _

theorem mem_marked_bases :
    e ∈ allTokens (markedBases p I a) j ↔ e.1 ∈ early p.A I j ∧
      e.2 ∈ (p.board a n j).live e.1 ∧ e.2 ∉ (a e.1).1 := by
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := mem_biUnion.mp h
    obtain ⟨inRow,marked⟩ := mem_inter.mp he
    obtain ⟨eq,hit⟩ := mem_list.mp inRow
    exact ⟨eq.symm ▸ i.property,eq.symm ▸ hit,mem_marked.mp marked⟩
  · rintro ⟨hi,live,no⟩
    exact mem_biUnion.mpr ⟨⟨e.1,hi⟩,mem_univ _,mem_inter.mpr
      ⟨mem_list.mpr ⟨rfl,live⟩,mem_marked.mpr no⟩⟩

theorem shared_eq (p : Run n m) (I : Finset (Fin n)) (a : Log n m) (j l : Fin m) :
    allTokens (markedBases p I a) j ∩ allTokens (markedBases p I a) l =
      shared p (early p.A I j ∩ early p.A I l) {j,l} a := by
  ext e
  simp only [mem_inter,mem_marked_bases,mem_shared,forall_mem_insert,mem_singleton,forall_eq]
  tauto

theorem early_focus (hi : i ∈ early A I j) : focus A {j} i = ∅ := by
  have no := mem_compl.mp (mem_early.mp hi).2
  simp [focus,no]

theorem shared_focus (hi : i ∈ early A I j ∩ early A I l) : focus A {j,l} i = ∅ := by
  have a := mem_compl.mp (mem_early.mp (mem_inter.mp hi).1).2
  have b := mem_compl.mp (mem_early.mp (mem_inter.mp hi).2).2
  ext x
  simp [focus]
  aesop

end RotaPacking.Late
