module

public import RotaRectangular.Packing.Kernel
public import RotaRectangular.Packing.Prefix
public import RotaRectangular.Packing.Sequence

/-! Sampling without replacement with a lower floor on denominators.
A missing draw terminates the cell, leaving all later draws missing. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Walk

namespace RotaPacking.Padded

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {w : ℝ} {h t : ℕ}
  {T : Finset Y} {a : Path h (Option Y)} {y : Y}

omit [Fintype Y] [DecidableEq Y] in
theorem draw_total (hw : 0 < w) (T : Finset Y) :
    T.card * chance w T.card ≤ 1 := by
  rw [chance,← div_eq_mul_inv,div_le_one (lt_max_of_lt_left hw)]
  exact le_max_right ..

def draw (hw : 0 < w) (T : Finset Y) : Law (Option Y) where
  w x := x.elim (1 - T.card * chance w T.card) (fun y => bit (y ∈ T) * chance w T.card)
  nn x := by
    cases x with
    | none => exact sub_nonneg.mpr (draw_total hw T)
    | some y => exact mul_nonneg (bit_nn _) (chance_nonneg hw _)
  total := by
    have eq : ∑ y : Y, bit (y ∈ T) = T.card := by
      classical
      have h : ∑ y : Y, bit (y ∈ T) = ∑ y : Y, if y ∈ T then (1 : ℝ) else 0 :=
        sum_congr rfl fun y _ => by by_cases hy : y ∈ T <;> simp [hy]
      rw [h,sum_boole]
      simp
    rw [Fintype.sum_option]
    simp only [Option.elim,← sum_mul,eq]
    ring

def seen (t : ℕ) (a : Path h (Option Y)) :=
  univ.filter fun y => ∃ s < t, get a s = some y

def valid (t : ℕ) (a : Path h (Option Y)) := (seen t a).card = t

@[simp] theorem seen_zero (a : Path h (Option Y)) : seen 0 a = ∅ := by
  ext y
  simp [seen]

theorem mem_seen : y ∈ seen t a ↔ ∃ s < t, get a s = some y := by simp [seen]

theorem seen_past (a : Path h (Option Y)) (t : ℕ) :
    seen t (take t a) = seen t a := by
  ext y
  simp only [mem_seen,get_take]
  exact exists_congr fun i => and_congr_right fun hi => by simp [hi]

theorem seen_none (e : get a t = none) : seen (t+1) a = seen t a := by
  ext y
  simp only [mem_seen]
  constructor
  · rintro ⟨i,hi,h⟩
    have ne : i ≠ t := by rintro rfl; simp [e] at h
    exact ⟨i,by omega,h⟩
  · exact fun ⟨i,hi,h⟩ => ⟨i,by omega,h⟩

theorem seen_some (e : get a t = some y) : seen (t+1) a = insert y (seen t a) := by
  ext z
  simp only [mem_seen,mem_insert]
  constructor
  · rintro ⟨i,hi,h⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
    · left; exact Option.some.inj (h.symm.trans e)
    · right; exact ⟨i,hi,h⟩
  · rintro (rfl|⟨i,hi,h⟩)
    · exact ⟨t,by omega,e⟩
    · exact ⟨i,by omega,h⟩

theorem seen_card (t : ℕ) (a : Path h (Option Y)) : (seen t a).card ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    cases e : get a t with
    | none => rw [seen_none e]; omega
    | some y => rw [seen_some e]; exact (card_insert_le ..).trans (Nat.add_le_add_right ih _)

theorem valid_prev (v : valid (t+1) a) :
    valid t a ∧ ∃ y ∉ seen t a, get a t = some y := by
  unfold valid at *
  have b := seen_card t a
  cases e : get a t with
  | none => rw [seen_none e] at v; omega
  | some y =>
    rw [seen_some e] at v
    have ne : y ∉ seen t a := by
      intro he
      rw [insert_eq_of_mem he] at v
      omega
    rw [card_insert_of_notMem ne] at v
    exact ⟨by omega,y,ne,rfl⟩

def transition (hw : 0 < w) (T : Finset Y) : Kernel h (Option Y) :=
  fun t a =>
    if (seen t a).card = t then draw hw (T \ seen t a)
    else Law.point none

def sample (hw : 0 < w) (T : Finset Y) : Law (Path h (Option Y)) :=
  law (transition hw T)

theorem step_value (hw : 0 < w) (T : Finset Y) (v : valid t a) (y : Y) :
    (transition hw T t (take t a)).w (some y) =
      bit (y ∈ T \ seen t a) * chance w (T \ seen t a).card := by
  simp only [transition,seen_past,show (seen t a).card = t from v,↓reduceIte]
  rfl

theorem step_stop (hw : 0 < w) (T : Finset Y) (v : ¬ valid t a) (y : Y) :
    (transition hw T t (take t a)).w (some y) = 0 := by
  simp [transition,seen_past,show (seen t a).card ≠ t from v,Law.point]

theorem prefix_prob (hw : 0 < w) (T : Finset Y) (v : valid t a) :
    prob (transition hw T) t a =
      bit (seen t a ⊆ T) * ∏ i ∈ range t, chance w (T.card - (i : ℝ)) := by
  induction t with
  | zero => simp [prob]
  | succ t ih =>
    obtain ⟨prev,y,ne,eq⟩ := valid_prev v
    rw [prob_step,ih prev,eq,step_value _ _ prev,seen_some eq,prod_range_succ]
    by_cases sub : seen t a ⊆ T
    · rw [card_sdiff_of_subset sub,show (seen t a).card = t from prev,
        Nat.cast_sub (show t ≤ T.card from (show t = (seen t a).card from Eq.symm prev).trans_le
          (card_le_card sub))]
      simp [insert_subset_iff,sub,ne]
      ring
    · simp [sub,insert_subset_iff]

end RotaPacking.Padded
