module

public import RotaRectangular.Packing.Target

/-! A deterministic column state. After contracting a token we update
every live basis, including those of rows already played. Keeping these
extra bases is harmless and avoids partial rank invariants. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular

namespace RotaPacking

structure Column (n : ℕ) where
  used : Finset (Token n)
  live : Fin n → Finset (Fin n)

namespace Column

variable {n d : ℕ} {s : Column n} {ρ : Finset (Token n) → ℕ}
  {i l x : Fin n}

def row (i : Fin n) : Fin n ↪ Token n := ⟨fun x => (i,x),fun _ _ h => congrArg Prod.snd h⟩

def lists (s : Column n) (i : Fin n) := (s.live i).map (row i)

@[simp] theorem row_val (i x : Fin n) : row i x = (i,x) := rfl

@[simp] theorem mem_list {e : Token n} : e ∈ s.lists i ↔ e.1 = i ∧ e.2 ∈ s.live i := by
  obtain ⟨j,y⟩ := e
  simp [lists,eq_comm (a:=i),and_comm]

@[simp] theorem list_card (s : Column n) (i : Fin n) : (s.lists i).card = (s.live i).card :=
  card_map _

structure Valid (ρ : Finset (Token n) → ℕ) (s : Column n) (d : ℕ) : Prop where
  law : RankLaw ρ
  used : ρ s.used = s.used.card
  top : ∀ U, residual ρ s.used U ≤ d
  size : ∀ i, (s.live i).card = d
  basis : ∀ i, residual ρ s.used (s.lists i) = d

def empty (n : ℕ) : Column n := ⟨∅,fun _ => univ⟩

theorem valid_empty (h : RowRank n n ρ) : Valid ρ (empty n) n := by
  refine ⟨h.toRankLaw,rank_empty h.toRankLaw,?_,fun i => by simp [empty],?_⟩
  · intro U
    exact (Nat.sub_le _ _).trans ((h.mono (subset_univ _)).trans_eq h.full)
  · intro i
    have eq : (empty n).lists i = univ.image (fun x : Fin n => (i,x)) := by
      ext y
      simp [lists,empty]
    rw [eq,residual,show (empty n).used = ∅ from rfl,empty_union,h.rows,
      rank_empty h.toRankLaw,Nat.sub_zero]

def restart (s : Column n) : Column n := ⟨∅,s.live⟩

theorem Valid.restart (v : Valid ρ s d) : Valid (residual ρ s.used) s.restart d := by
  have law := residual_law v.law s.used
  have eq : residual (residual ρ s.used) s.restart.used = residual ρ s.used := by
    rw [residual_residual v.law,show s.restart.used = ∅ from rfl,union_empty]
  exact ⟨law,rank_empty law,by rw [eq]; exact v.top,v.size,by rw [eq]; exact v.basis⟩

structure Coupling (ρ : Finset (Token n) → ℕ) (s : Column n) (i l : Fin n)
    (f : Fin n → Fin n) : Prop where
  into : ∀ x ∈ s.live i, f x ∈ s.live l
  inj : Set.InjOn f (s.live i : Set (Fin n))
  onto : ∀ y ∈ s.live l, ∃ x ∈ s.live i, f x = y
  exchange : ∀ x ∈ s.live i,
    residual ρ s.used (insert (i,x) ((s.lists l).erase (l,f x))) = (s.live l).card

theorem Valid.coupling (v : Valid ρ s d) (i l : Fin n) :
    ∃ f, Coupling ρ s i l f := by
  have bas (j) : residual ρ s.used (s.lists j) = (s.lists j).card := by
    rw [v.basis,list_card,v.size]
  obtain ⟨p,hp⟩ := RotaPacking.exchange (residual_law v.law s.used) (bas i) (bas l)
    (by simp [v.size]) (by simpa [v.size] using v.top)
  let ei : ↥(s.live i) ≃ ↥(s.lists i) := equivMap (row i) _
  let el : ↥(s.live l) ≃ ↥(s.lists l) := equivMap (row l) _
  let e := (ei.trans p).trans el.symm
  let f (x : Fin n) := if h : x ∈ s.live i then (e ⟨x,h⟩).val else x
  have eq (x : Fin n) (hx : x ∈ s.live i) : f x = (e ⟨x,hx⟩).val := by simp [f,hx]
  refine ⟨f,fun x hx => by rw [eq x hx]; exact (e _).property,?_,?_,?_⟩
  · intro x hx y hy h
    rw [eq x hx,eq y hy] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · intro y hy
    let x := e.symm ⟨y,hy⟩
    exact ⟨x.val,x.property,by rw [eq _ x.property]; exact congrArg Subtype.val (e.apply_symm_apply _)⟩
  · intro x hx
    let a : ↥(s.live i) := ⟨x,hx⟩
    have he : p (ei a) = el (e a) := (el.apply_symm_apply (p (ei a))).symm
    have t := hp (ei a)
    rw [he,list_card] at t
    rw [eq x hx]
    exact t

def transfer (ρ : Finset (Token n) → ℕ) (s : Column n) (i l : Fin n) : Fin n → Fin n := by
  classical
  exact if h : ∃ f, Coupling ρ s i l f then h.choose else id

theorem Valid.transfer (v : Valid ρ s d) (i l : Fin n) :
    Coupling ρ s i l (Column.transfer ρ s i l) := by
  classical
  unfold Column.transfer
  rw [dite_eq_left (v.coupling i l)]
  exact (v.coupling i l).choose_spec

end Column
end RotaPacking
