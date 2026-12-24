module

public import RotaRectangular.Packing.Drive
public import RotaRectangular.Packing.Columns

/-! Main stage with fixed active columns by row. A frame records allowed
tokens, the success flag, and the partial assignment. The column state is
a deterministic function of its own assignment history. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular RotaPacking.Column RotaPacking.Seq

namespace RotaPacking.Main

abbrev Frame (n m : ℕ) := Finset (Fin n) × Bool × (Fin m → Option (Fin n))
abbrev Log (n m : ℕ) := Path n (Frame n m)
abbrev Pattern (n m : ℕ) := Fin n → Finset (Fin m)
abbrev Ranks (n m : ℕ) := Fin m → Finset (Token n) → ℕ

variable {n m t u : ℕ} {A : Pattern n m} {ρ : Ranks n m} {a b : Log n m}
  {j l : Fin m} {i x : Fin n}

def stream (a : Log n m) (j : Fin m) : Stream n := fun t =>
  if h : t < n then ((a ⟨t,h⟩).2.2 j).map (fun x => (⟨t,h⟩,x)) else none

def state (ρ : Ranks n m) (a : Log n m) (t : ℕ) (j : Fin m) :=
  drive (ρ j) (Column.empty n) (stream a j) t

def degree (A : Pattern n m) (t : ℕ) (j : Fin m) :=
  n - ((range t).filter fun i => ∃ h : i < n, j ∈ A ⟨i,h⟩).card

def activeRows (A : Pattern n m) (j : Fin m) := univ.filter fun i => j ∈ A i

def pool (ρ : Ranks n m) (a : Log n m) (t : ℕ) (i : Fin n) (j : Fin m) :=
  (state ρ a t j).live i

structure Sound (A : Pattern n m) (L : Fin m → Finset (Fin n)) (r : Frame n m)
    (i : Fin n) : Prop where
  success : r.2.1 = true
  full : ∀ j, (r.2.2 j).isSome = true ↔ j ∈ A i
  inj : ∀ j l x, r.2.2 j = some x → r.2.2 l = some x → j = l
  source : ∀ j x, r.2.2 j = some x → x ∈ L j ∩ r.1

def Played (ρ : Ranks n m) (A : Pattern n m) (a : Log n m) (t : ℕ) :=
  ∀ i : Fin n, i.val < t → Sound A (pool ρ a i.val i) (a i) i

@[simp] theorem stream_at (a : Log n m) (j : Fin m) (i : Fin n) :
    stream a j i.val = ((a i).2.2 j).map (fun x => (i,x)) := by simp [stream]

theorem state_eq (ρ : Ranks n m) (j : Fin m)
    (h : ∀ i : Fin n, i.val < t → (a i).2.2 j = (b i).2.2 j) :
    state ρ a t j = state ρ b t j := by
  apply drive_known
  intro u hu
  by_cases h' : u < n
  · simp [stream,h',h ⟨u,h'⟩ hu]
  · simp [stream,h']

theorem known (ρ : Ranks n m) (h : Seq.take t a = Seq.take t b) : state ρ a t = state ρ b t := by
  funext j
  apply state_eq
  intro i hi
  have he : a i = b i := by simpa [Seq.get] using take_iff.mp h i.val hi
  rw [he]

@[simp] theorem state_take (ρ : Ranks n m) (a : Log n m) (t : ℕ) :
    state ρ (Seq.take t a) t = state ρ a t := by
  funext j
  exact state_eq ρ _ fun i hi => by simp [Seq.take,hi]

theorem state_step (ρ : Ranks n m) (a : Log n m) (i : Fin n) (j : Fin m) :
    state ρ a (i.val+1) j =
      move (ρ j) (state ρ a i.val j) (((a i).2.2 j).map (fun x => (i,x))) := by
  simp [state,drive_step]

theorem used (ρ : Ranks n m) (a : Log n m) (j : Fin m) (i x : Fin n) (t : ℕ) :
    (i,x) ∈ (state ρ a t j).used ↔ i.val < t ∧ (a i).2.2 j = some x := by
  rw [state,drive_used,show (Column.empty n).used = ∅ from rfl,or_iff_right (notMem_empty _)]
  constructor
  · rintro ⟨u,hu,h⟩
    by_cases hn : u < n
    · change stream a j (⟨u,hn⟩:Fin n).val = _ at h
      rw [stream_at,Option.map_eq_some_iff] at h
      obtain ⟨y,hy,e⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨hu,hy⟩
    · simp [stream,hn] at h
  · rintro ⟨hi,h⟩
    exact ⟨i.val,hi,by simp [h]⟩

theorem pool_mono (ρ : Ranks n m) (a : Log n m) (i : Fin n) (j : Fin m)
    (h : u ≤ t) : pool ρ a t i j ⊆ pool ρ a u i j :=
  drive_mono _ _ _ _ h

namespace Played

variable (p : Played ρ A a t)
include p

theorem restrict (h : u ≤ t) : Played ρ A a u := fun i hi => p i (hi.trans_le h)

theorem legal (j : Fin m) : Legal (ρ j) (Column.empty n) (stream a j) t := by
  intro u hu i x e
  by_cases hn : u < n
  · change stream a j (⟨u,hn⟩:Fin n).val = _ at e
    rw [stream_at,Option.map_eq_some_iff] at e
    obtain ⟨y,hy,r⟩ := e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    exact (mem_inter.mp ((p ⟨u,hn⟩ hu).source j y hy)).1
  · simp [stream,hn] at e

theorem count (j : Fin m) : n - tally (stream a j) t = degree A t j := by
  unfold degree tally
  congr 2
  apply filter_congr
  intro u hu
  by_cases h : u < n
  · simpa [stream,h] using (p ⟨u,h⟩ (mem_range.mp hu)).full j
  · simp [stream,h]

theorem valid (rows : ∀ j, RowRank n n (ρ j)) (j : Fin m) :
    Valid (ρ j) (state ρ a t j) (degree A t j) := by
  rw [← p.count j]
  exact (p.legal j).valid (valid_empty (rows j))

theorem fresh (ne : j ≠ l) : Disjoint (state ρ a t j).used (state ρ a t l).used := by
  apply disjoint_left.mpr
  rintro ⟨i,x⟩ hj hl
  rw [used] at hj hl
  exact ne ((p i hj.1).inj j l x hj.2 hl.2)

theorem allowed (h : (i,x) ∈ (state ρ a t j).used) : x ∈ (a i).1 := by
  rw [used] at h
  exact (mem_inter.mp ((p i h.1).source j x h.2)).2

end Played

theorem Played.covers (p : Played ρ A a n) (j : Fin m) :
    Covers (state ρ a n j).used (activeRows A j) := by
  constructor
  · rintro ⟨i,x⟩ h
    rw [used] at h
    exact mem_filter.mpr ⟨mem_univ _,((p i i.isLt).full j).mp (by simp [h.2])⟩
  · intro i hi
    have yes := ((p i i.isLt).full j).mpr (mem_filter.mp hi).2
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp yes
    refine ⟨(i,x),⟨(used ..).mpr ⟨i.isLt,hx⟩,rfl⟩,?_⟩
    rintro ⟨l,y⟩ ⟨h,e⟩
    change l = i at e
    subst l
    rw [used] at h
    rw [Option.some.inj (h.2.symm.trans hx)]

end RotaPacking.Main
