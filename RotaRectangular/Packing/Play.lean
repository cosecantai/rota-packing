module

public import RotaRectangular.Packing.Column

/-! Deterministic update, the inverse deletion map, and exact list sizes.
The coupling is fixed as a function of the column state before the draw. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking.Column

variable {n d : ℕ} {s : Column n} {ρ : Finset (Token n) → ℕ}
  {i l x y : Fin n} {S : Finset (Fin n)}

def play (ρ : Finset (Token n) → ℕ) (s : Column n) (i x : Fin n) : Column n :=
  ⟨insert (i,x) s.used,fun l => (s.live l).erase (transfer ρ s i l x)⟩

@[simp] theorem play_used (ρ : Finset (Token n) → ℕ) (s : Column n) (i x : Fin n) :
    (play ρ s i x).used = insert (i,x) s.used := rfl

@[simp] theorem play_live (ρ : Finset (Token n) → ℕ) (s : Column n) (i x l : Fin n) :
    (play ρ s i x).live l = (s.live l).erase (transfer ρ s i l x) := rfl

theorem play_lists (ρ : Finset (Token n) → ℕ) (s : Column n) (i x l : Fin n) :
    (play ρ s i x).lists l = (s.lists l).erase (l,transfer ρ s i l x) := by
  rw [lists,play_live,map_erase,lists,row_val]

def source (ρ : Finset (Token n) → ℕ) (s : Column n) (i l y : Fin n) : Fin n := by
  classical
  exact if h : ∃ x ∈ s.live i, transfer ρ s i l x = y then h.choose else y

namespace Valid

variable (v : Valid ρ s d)
include v

theorem one (hx : x ∈ s.live i) : residual ρ s.used {(i,x)} = 1 := by
  have mem : (i,x) ∈ s.lists i := mem_list.mpr ⟨rfl,hx⟩
  have indep : residual ρ s.used (s.lists i) = (s.lists i).card :=
    by rw [v.basis,list_card,v.size]
  exact (indep_subset (residual_law v.law _) indep (singleton_subset_iff.mpr mem)).trans
    (card_singleton _)

theorem unused (hx : x ∈ s.live i) : (i,x) ∉ s.used := by
  intro bad
  have eq := v.one hx
  simp [residual,bad] at eq

theorem positive (hx : x ∈ s.live i) : 0 < d := (card_pos.mpr ⟨x,hx⟩).trans_eq (v.size _)

theorem update (hx : x ∈ s.live i) : Valid ρ (play ρ s i x) (d-1) := by
  have e : residual ρ (play ρ s i x).used = residual (residual ρ s.used) {(i,x)} := by
    rw [residual_residual v.law,union_singleton,play_used]
  refine ⟨v.law,?_,?_,?_,?_⟩
  · rw [play_used,← union_singleton]
    exact (lift_indep v.law v.used (by rw [v.one hx,card_singleton])).1
  · intro U
    rw [e,residual,v.one hx]
    exact Nat.sub_le_sub_right (v.top _) _
  · intro l
    rw [play_live,card_erase_of_mem ((v.transfer i l).into x hx),v.size]
  · intro l
    rw [e,residual,singleton_union,play_lists,(v.transfer i l).exchange _ hx,v.size,v.one hx]

theorem same (hx : x ∈ s.live i) : Column.transfer ρ s i i x = x := by
  let f := Column.transfer ρ s i i
  have ok := v.transfer i i
  by_contra ne
  have mem : (i,x) ∈ (s.lists i).erase (i,f x) :=
    mem_erase.mpr ⟨fun e => ne (congrArg Prod.snd e.symm),mem_list.mpr ⟨rfl,hx⟩⟩
  have eq := ok.exchange _ hx
  rw [insert_eq_of_mem mem] at eq
  have p : (i,f x) ∈ s.lists i := mem_list.mpr ⟨rfl,ok.into x hx⟩
  have bd := (residual_law v.law s.used).bound ((s.lists i).erase (i,f x))
  rw [eq,card_erase_of_mem p,list_card] at bd
  have := card_pos.mpr (show (s.live i).Nonempty from ⟨x,hx⟩)
  omega

theorem preimage (i : Fin n) (hy : y ∈ s.live l) :
    source ρ s i l y ∈ s.live i ∧ Column.transfer ρ s i l (source ρ s i l y) = y := by
  classical
  unfold source
  rw [dite_eq_left ((v.transfer i l).onto _ hy)]
  exact ((v.transfer i l).onto _ hy).choose_spec

theorem deletion (hx : x ∈ s.live i) (hy : y ∈ s.live l) :
    y ∈ (play ρ s i x).live l ↔ x ≠ source ρ s i l y := by
  obtain ⟨h,e⟩ := v.preimage i hy
  rw [play_live,mem_erase,and_iff_left hy]
  exact ⟨fun ne eq => ne (eq.symm ▸ e.symm),
    fun ne eq => ne ((v.transfer i l).inj hx h (eq.symm.trans e.symm))⟩

theorem blocked (i : Fin n) (sub : S ⊆ s.live l) :
    let W := S.image (source ρ s i l)
    W ⊆ s.live i ∧ W.card = S.card ∧
      ∀ x ∈ s.live i, S ⊆ (play ρ s i x).live l ↔ x ∉ W := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (v.preimage i (sub hy)).1
  · apply card_image_iff.mpr
    intro y hy z hz eq
    have e := (v.preimage i (sub hy)).2
    rw [eq] at e
    exact e.symm.trans (v.preimage i (sub hz)).2
  · intro x hx
    constructor
    · intro ok hi
      obtain ⟨y,hy,e⟩ := mem_image.mp hi
      exact (v.deletion hx (sub hy)).mp (ok hy) e.symm
    · exact fun out y hy =>
        (v.deletion hx (sub hy)).mpr (fun e => out (mem_image.mpr ⟨y,hy,e.symm⟩))

end Valid
end RotaPacking.Column
