module

public import RotaRectangular.Packing.Play
public import RotaRectangular.Packing.Sequence

/-! Causal iteration of the same column rule in either stage. Skipped
steps leave both rank and live lists unchanged. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Column

abbrev Stream (n : ℕ) := ℕ → Option (Token n)

def move {n : ℕ} (ρ : Finset (Token n) → ℕ) (s : Column n) : Option (Token n) → Column n
  | none => s
  | some (i,x) => play ρ s i x

def drive {n : ℕ} (ρ : Finset (Token n) → ℕ) (s : Column n) (f : Stream n) : ℕ → Column n
  | 0 => s
  | t+1 => move ρ (drive ρ s f t) (f t)

def tally {n : ℕ} (f : Stream n) (t : ℕ) :=
  ((range t).filter fun i => (f i).isSome).card

def Legal {n : ℕ} (ρ : Finset (Token n) → ℕ) (s : Column n) (f : Stream n) (t : ℕ) :=
  ∀ u < t, ∀ i x, f u = some (i,x) → x ∈ (drive ρ s f u).live i

variable {n d t u : ℕ} {ρ : Finset (Token n) → ℕ} {s : Column n} {f g : Stream n}

theorem tally_step (f : Stream n) (t : ℕ) :
    tally f (t+1) = tally f t + if (f t).isSome then 1 else 0 := by
  rw [tally,tally,range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (fun m => Nat.lt_irrefl t (mem_range.mp (mem_filter.mp m).1))]
  · rw [Nat.add_zero]

theorem drive_step (ρ : Finset (Token n) → ℕ) (s : Column n) (f : Stream n) (t : ℕ) :
    drive ρ s f (t+1) = move ρ (drive ρ s f t) (f t) := rfl

theorem drive_known (ρ : Finset (Token n) → ℕ) (s : Column n)
    (h : ∀ i < t, f i = g i) : drive ρ s f t = drive ρ s g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [drive_step,drive_step,h t (Nat.lt_succ_self _),
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem drive_used (ρ : Finset (Token n) → ℕ) (s : Column n) (f : Stream n)
    (e : Token n) (t : ℕ) :
    e ∈ (drive ρ s f t).used ↔ e ∈ s.used ∨ ∃ u < t, f u = some e := by
  induction t with
  | zero => simp [drive]
  | succ t ih =>
    rw [drive_step,Nat.exists_lt_succ_right]
    cases h : f t with
    | none => simp [move,ih]
    | some a =>
      rcases a with ⟨i,x⟩
      simp only [move,play_used,mem_insert,ih,Option.some.injEq]
      aesop

theorem drive_mono (ρ : Finset (Token n) → ℕ) (s : Column n) (f : Stream n)
    (i : Fin n) (h : u ≤ t) : (drive ρ s f t).live i ⊆ (drive ρ s f u).live i := by
  induction h with
  | refl => exact Subset.rfl
  | step h ih =>
    rw [drive_step]
    cases f _ with
    | none => exact ih
    | some a =>
      rcases a with ⟨l,x⟩
      exact (erase_subset _ _).trans ih

theorem Legal.restrict (h : Legal ρ s f t) (le : u ≤ t) : Legal ρ s f u :=
  fun a ha => h a (ha.trans_le le)

theorem Legal.valid (h : Legal ρ s f t) (v : Valid ρ s d) :
    Valid ρ (drive ρ s f t) (d - tally f t) := by
  induction t with
  | zero => simpa [drive,tally]
  | succ t ih =>
    have w := ih (h.restrict (Nat.le_succ _))
    rw [drive_step,tally_step]
    cases e : f t with
    | none => simpa [move]
    | some a =>
      rcases a with ⟨i,x⟩
      simpa [move,Nat.sub_sub] using w.update (h t (Nat.lt_succ_self _) i x e)

end RotaPacking.Column
