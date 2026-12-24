module

public import RotaRectangular.Packing.MainComparison
public import RotaRectangular.Packing.LocalSurvival

/-! Validity under the reference law. Its active tuple is precisely
the independent local draw conditioned on injectivity, including the
empty tuple on rows where all selected columns are holes. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.LocalDraw

namespace RotaPacking

theorem Law.extensional {Ω : Type*} [Fintype Ω] {P Q : Law Ω} (h : ∀ x, P.w x = Q.w x) :
    P = Q := by cases P; cases Q; congr 1; exact funext h

namespace Main

variable {n m k : ℕ} {p : Run n m} {a b : Log n m} {i : Fin n}
  {T D : Finset (Fin m)} {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}

theorem degree_step (A : Pattern n m) (i : Fin n) (j : Fin m) :
    degree A (i.val+1) j = degree A i.val j - (if j ∈ A i then 1 else 0) := by
  unfold degree
  rw [range_add_one,filter_insert]
  by_cases yes : j ∈ A i
  · have mem : ∃ h : i.val < n, j ∈ A ⟨i.val,h⟩ := ⟨i.isLt,yes⟩
    rw [ite_eq_left mem,card_insert_of_notMem (by simp),ite_eq_left yes,Nat.sub_sub]
  · have no : ¬ ∃ h : i.val < n, j ∈ A ⟨i.val,h⟩ := by simpa using yes
    rw [ite_eq_right no,ite_eq_right yes,Nat.sub_zero]

theorem degree_ge (A : Pattern n m) (t : ℕ) (j : Fin m) : n - t ≤ degree A t j := by
  unfold degree
  exact Nat.sub_le_sub_left ((card_filter_le ..).trans_eq (card_range _)) _

namespace Local

def decode (D : Finset (Fin m)) (i : Fin n) (x : Frame n m) (j : ↥D) :=
  (x.2.2 j.val).getD i

@[simp] theorem decode_code (D : Finset (Fin m)) (i : Fin n) (f : ↥D → Fin n) :
    decode D i (code D f) = f := by funext j; simp [decode]

theorem distribution {L : ↥D → Finset (Fin n)} (i : Fin n) (P : Law (Finset (Fin n)))
    (u : ∀ j, (L j).Nonempty) :
    (localRow L P).map (decode D i) = tuple u := by
  apply Law.extensional
  intro f
  by_cases emp : D = ∅
  · have eq (g : ↥D → Fin n) : g = f := by
      funext j
      exact ((show D.Nonempty from ⟨j.val,j.property⟩).ne_empty emp).elim
    rw [Law.mass_map,← Law.pr_singleton]
    have yes (g : ↥D → Fin n) : bit (g = f) = 1 := bit_yes (eq g)
    simp only [Law.pr,yes,Law.mean_const]
  · rw [ordinary emp u,Law.mass_map,Law.pr_map]
    simp [Law.pr_singleton]

variable (w : Calibrated p q P)
include w

theorem dimensions (h : Played p.ρ (focus p.A T) a i.val) (j : ↥(focus p.A T i)) :
    (lists p T i a j).card = degree p.A i.val j.val := by
  have v := h.valid w.rows j.val
  exact (v.size i).trans (degree_eq p.A _ (subset_selected _ _ _ j.property))

theorem rank_low (i : Fin n) (j : Fin m) :
    0 < degree p.A i.val j ∧ ((degree p.A i.val j:ℝ)⁻¹ ≤ invCap (p.b i.val)) := by
  have pos := (w.current i).rank
  have le := (w.ranks i j).1
  have d := (show 0 < p.b i.val/2 by positivity).trans_le le
  refine ⟨by exact_mod_cast d,?_⟩
  rw [invCap,inv_eq_one_div,show 10/p.b i.val/2 = 5/p.b i.val by ring,
    div_le_div_iff₀ d pos]
  linarith

theorem nonempty (h : Played p.ρ (focus p.A T) a i.val) (j : ↥(focus p.A T i)) :
    (lists p T i a j).Nonempty := by
  rw [← card_pos,dimensions w h]
  exact (rank_low w i j.val).1

theorem bounds (h : Played p.ρ (focus p.A T) a i.val) (j : ↥(focus p.A T i)) :
    ((lists p T i a j).card:ℝ)⁻¹ ≤ invCap (p.b i.val) := by
  rw [dimensions w h]
  exact (rank_low w i j.val).2

variable (s : Scale p q k δ) (short : T.card ≤ k)
include s short

theorem played (hit : (law (refKernel p P T)).w a ≠ 0) (t : ℕ) :
    Played p.ρ (focus p.A T) a t := by
  induction t with
  | zero => exact fun i h => (Nat.not_lt_zero _ h).elim
  | succ t ih =>
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact ih i lt
    subst t
    have step := Seq.local_support hit i
    rw [ref_at,show lists p T i (Seq.take i.val a) = lists p T i a by
      rw [lists,lists,p.board_take]] at step
    exact local_support (fun _ => rfl) (nonempty w ih) (cap_nn w i)
      (bounds w ih) (s.collisions w short i) step

end Local
end Main
end RotaPacking
