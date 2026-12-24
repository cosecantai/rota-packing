module

public import RotaRectangular.Packing.Shares

/-! A column's proposal clock only counts draws allocated to this
column. A padded draw still occupies its position in its cell. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main

namespace RotaPacking.Late

variable {n m t u a : ℕ} {c : Fin n → ℕ} {i l : Fin n}

def offset (c : Fin n → ℕ) (t : ℕ) := ∑ i, if i.val < t then c i else 0

@[simp] theorem offset_zero (c : Fin n → ℕ) : offset c 0 = 0 := by simp [offset]

theorem offset_full (c : Fin n → ℕ) : offset c n = ∑ i, c i := by simp [offset]

theorem offset_next (c : Fin n → ℕ) (i : Fin n) :
    offset c (i.val+1) = offset c i.val + c i := by
  have eq (l : Fin n) : (if l.val < i.val+1 then c l else 0) =
      (if l.val < i.val then c l else 0) + if l = i then c i else 0 := by
    by_cases e : l = i
    · simp [e]
    · have := Fin.val_ne_of_ne e
      split_ifs <;> omega
  simp only [offset,eq,sum_add_distrib]
  simp

theorem offset_mono (c : Fin n → ℕ) (le : t ≤ u) : offset c t ≤ offset c u := by
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

theorem offset_order (c : Fin n → ℕ) (h : i.val < l.val) :
    offset c i.val + c i ≤ offset c l.val := by
  rw [← offset_next]
  exact offset_mono c h

theorem offset_last (ha : a < c i) : offset c i.val + a < offset c n :=
  (Nat.add_lt_add_left ha _).trans_le ((offset_next c i).symm.trans_le (offset_mono c i.isLt))

theorem before (ha : a < c i) (hu : u < c l) :
    offset c i.val + a < offset c l.val + u ↔
      i.val < l.val ∨ i = l ∧ a < u := by
  rcases lt_trichotomy i.val l.val with lt|eq|gt
  · have := offset_order c lt
    omega
  · obtain rfl := Fin.ext eq
    simp
  · have := offset_order c gt
    omega

theorem locate_exists (ht : t < offset c n) :
    ∃ i : Fin n, offset c i.val ≤ t ∧ t < offset c i.val + c i := by
  suffices ∀ u ≤ n, t < offset c u →
      ∃ i : Fin n, offset c i.val ≤ t ∧ t < offset c i.val + c i from this n le_rfl ht
  intro u
  induction u with
  | zero => simp
  | succ u ih =>
    intro le lt
    let i : Fin n := ⟨u,le⟩
    by_cases early : t < offset c u
    · exact ih (by omega) early
    · exact ⟨i,le_of_not_gt early,(offset_next c i).symm ▸ lt⟩

def locate (c : Fin n → ℕ) (t : ℕ) : Option (Fin n × ℕ) :=
  if ht : t < offset c n then
    let i := (locate_exists ht).choose
    some (i,t-offset c i.val)
  else none

theorem locate_at (ha : a < c i) :
    locate c (offset c i.val + a) = some (i,a) := by
  have ht := offset_last ha
  rw [locate,dite_eq_left ht]
  let l := (locate_exists ht).choose
  have h : offset c l.val ≤ offset c i.val + a ∧
      offset c i.val + a < offset c l.val + c l := (locate_exists ht).choose_spec
  have eq : l = i := by
    rcases lt_trichotomy i.val l.val with lt|eq|gt
    · have := offset_order c lt
      omega
    · exact Fin.ext eq.symm
    · have := offset_order c gt
      omega
  change some (l,offset c i.val + a - offset c l.val) = _
  simp [eq]

theorem position (ht : t < offset c n) :
    ∃ i a, a < c i ∧ t = offset c i.val + a := by
  obtain ⟨i,lo,hi⟩ := locate_exists ht
  exact ⟨i,t-offset c i.val,by omega,by omega⟩

def charge (A : Pattern n m) (h : Fin n → ℕ) (j : Fin m) (i : Fin n) :=
  if j ∈ holesAt A i then h i else 0

variable {A : Pattern n m} {h : Fin n → ℕ} {j : Fin m}

@[simp] theorem charged : a < charge A h j i ↔ j ∈ holesAt A i ∧ a < h i := by
  unfold charge
  split <;> simp_all

abbrev Row (h : Fin n → ℕ) (m : ℕ) (i : Fin n) := Fin m → Path (h i) (Option (Fin n))
abbrev Action (h : Fin n → ℕ) (m : ℕ) := (i : Fin n) → Row h m i
abbrev Book (h : Fin n → ℕ) (m : ℕ) := Path n (Action h m)

def source (A : Pattern n m) (z : Book h m) (j : Fin m) (t : ℕ) : Option (Token n) :=
  (locate (charge A h j) t).bind fun v => (Seq.get (z v.1 v.1 j) v.2).map (Prod.mk v.1)

theorem source_at (z : Book h m) (ha : a < charge A h j i) :
    source A z j (offset (charge A h j) i.val + a) =
      (Seq.get (z i i j) a).map (Prod.mk i) := by
  simp [source,locate_at ha]

end RotaPacking.Late
