module

public import RotaRectangular.Packing.Padded
public import RotaRectangular.Packing.PathBound

/-! When enough choices remain, every supported path consists of h
different members of the list. Before a stop the transition is uniform. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Walk

namespace RotaPacking.Padded

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {w : ℝ} {h t : ℕ}
  {T : Finset Y} {a : Path h (Option Y)} {y : Y} {hw : 0 < w}

theorem supported_step (ha : (sample hw T).w a ≠ 0) (ht : t < h)
    (e : get a t = some y) : valid t a ∧ y ∈ T \ seen t a := by
  have p := past_hit (transition hw T) ha ht
  rw [e] at p
  by_cases v : valid t a
  · rw [step_value _ _ v] at p
    exact ⟨v,by by_contra hn; simp [hn] at p⟩
  · exact (p (step_stop hw T v y)).elim

theorem supported_seen (ha : (sample hw T).w a ≠ 0) (ht : t ≤ h) : seen t a ⊆ T := by
  intro y hy
  obtain ⟨s,hs,e⟩ := mem_seen.mp hy
  exact (mem_sdiff.mp (supported_step ha (hs.trans_le ht) e).2).1

theorem remaining (room : w + h ≤ T.card) (a : Path h (Option Y)) (ht : t ≤ h) :
    w ≤ ((T \ seen t a).card : ℝ) := by
  have bd : T.card ≤ (T \ seen t a).card + h := by
    have le := card_le_card (show T ⊆ (T \ seen t a) ∪ seen t a by
      intro e he; by_cases p : e ∈ seen t a <;> simp [p,he])
    exact le.trans ((card_union_le ..).trans (Nat.add_le_add_left ((seen_card _ _).trans ht) _))
  have b := Nat.cast_le (α := ℝ) |>.mpr bd
  rw [Nat.cast_add] at b
  linarith

theorem no_gap (hw : 0 < w) (room : w ≤ T.card) : (draw hw T).w none = 0 := by
  change 1 - T.card * chance w T.card = 0
  rw [chance,max_eq_right room,mul_inv_cancel₀ (hw.trans_le room).ne',sub_self]

theorem supported_full (ha : (sample hw T).w a ≠ 0) (room : w + h ≤ T.card)
    (ht : t ≤ h) : valid t a := by
  induction t with
  | zero => simp [valid]
  | succ t ih =>
    have prev := ih (by omega)
    cases e : get a t with
    | none =>
      have bad := past_hit (transition hw T) ha ht
      rw [e] at bad
      simp only [transition,seen_past,show (seen t a).card = t from prev,↓reduceIte] at bad
      exact (bad (no_gap hw (remaining room a (by omega : t ≤ h)))).elim
    | some y =>
      rw [valid,seen_some e,card_insert_of_notMem (mem_sdiff.mp (supported_step ha ht e).2).2]
      exact congrArg Nat.succ prev

theorem uniform_step (hw : 0 < w) (room : w ≤ T.card) (f : Option Y → ℝ) :
    (draw hw T).mean f = (∑ y ∈ T, f (some y)) / T.card := by
  rw [Law.mean,Fintype.sum_option,no_gap hw room,zero_mul,zero_add,div_eq_mul_inv,sum_mul]
  rw [← sum_filter_of_ne (s := univ) (p := fun y => y ∈ T)]
  · simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun y hy => ?_
    change bit (y ∈ T) * chance w T.card * _ = _
    rw [bit_yes hy,one_mul,chance,max_eq_right room,mul_comm]
  · intro y _ hy
    by_contra out
    change bit (y ∈ T) * chance w T.card * _ ≠ 0 at hy
    simp [out] at hy

theorem step_mean (ha : (sample hw T).w a ≠ 0) (room : w + h ≤ T.card)
    (ht : t < h) (f : Option Y → ℝ) :
    (transition hw T t (take t a)).mean f =
      (∑ y ∈ T \ seen t a, f (some y)) / (T \ seen t a).card := by
  have prev := supported_full ha room ht.le
  simp only [transition,seen_past,show (seen t a).card = t from prev,↓reduceIte]
  exact uniform_step hw (remaining room a ht.le) f

theorem prod_seen (v : valid t a) (f : Option Y → ℝ) :
    (∏ i ∈ range t, f (get a i)) = ∏ y ∈ seen t a, f (some y) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨prev,y,ne,e⟩ := valid_prev v
    rw [prod_range_succ,ih prev,e,seen_some e,prod_insert ne,mul_comm]

theorem sampling_moment (hw : 0 < w) (room : w + h ≤ T.card)
    (f : Y → ℝ) (nn : ∀ y, 0 ≤ f y) {g : ℝ} (ng : 0 ≤ g)
    (bound : ∀ U ⊆ T, T.card ≤ U.card + h → (∑ y ∈ U, f y) ≤ g * U.card) :
    (sample hw T : Law (Path h (Option Y))).mean
      (fun a => ∏ y ∈ seen h a, f y) ≤ g^h := by
  let F (x : Option Y) := x.elim 0 f
  have eq : (sample hw T : Law (Path h (Option Y))).mean (fun a => ∏ y ∈ seen h a, f y) =
      (law (transition (h:=h) hw T)).mean (fun a => ∏ i ∈ range h, F (get a i)) := by
    refine Law.mean_congr _ fun a ha => ?_
    exact (prod_seen (supported_full ha room le_rfl) F).symm
  rw [eq]
  refine product_bound _ F g (fun x => by cases x; exact le_rfl; exact nn _) ng ?_
  intro i hi a ha
  rw [step_mean ha room hi]
  apply (div_le_iff₀ (hw.trans_le (remaining room a hi.le))).mpr
  refine bound _ sdiff_subset ?_
  rw [card_sdiff_of_subset (supported_seen ha hi.le)]
  have := seen_card i a
  omega

end RotaPacking.Padded
