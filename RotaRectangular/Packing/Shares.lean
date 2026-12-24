module

public import RotaRectangular.Packing.LateStep

/-! P9 after the initial restriction. The scalar observable of a hole
is the fraction of its live tokens in the unused set. Its index set is
frozen when the main row is played. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Column

namespace RotaPacking.Main

variable {n m : ℕ} {p : Run n m} {a : Log n m} {i : Fin n} {j : Fin m}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))}

def holesAt (A : Pattern n m) (i : Fin n) := (A i)ᶜ
def density (A : Pattern n m) (i : Fin n) := fraction n (holesAt A i)

structure Restricted (p : Run n m) (q : Fin n → ℝ) (i : Fin n) : Prop extends LateStep p q i where
  sparse : 2*slack p.A i ≤ Real.exp (-p.z/8)
  left : error p.z p.c (p.b n) (2*slack p.A i) 1 ≤ precision * slack p.A i
  right : deviation p.c p.z (p.b n) (density p.A i) ≤ precision * density p.A i
  start : tolerance p.c * Real.sqrt (p.z/p.b i.val) ≤
    precision * Real.sqrt (density p.A i * slack p.A i)
  finish : error p.z p.c (p.b n) (2*slack p.A i) (Real.sqrt (2+(1200:ℕ))) ≤
    precision * Real.sqrt (density p.A i * slack p.A i)

theorem slack_le (A : Pattern n m) (i : Fin n) : slack A i ≤ 1 :=
  sub_le_self _ (fraction_nn ..)

theorem density_le {A : Pattern n m} (small : m ≤ n) (i : Fin n) :
    density A i ≤ slack A i := by
  have e : (holesAt A i).card + (A i).card = m := by simp [holesAt,card_compl_add_card]
  have le : ((holesAt A i).card:ℝ) + (A i).card ≤ n := by exact_mod_cast e.le.trans small
  unfold density slack fraction
  rw [le_sub_iff_add_le,← add_div]
  exact div_le_one_of_le₀ le (by positivity)

namespace Run

def share (p : Run n m) (i : Fin n) (j : Fin m) :=
  p.loadAt i (fun _ _ => j) (index p.A i)

def shareGood (p : Run n m) (i : Fin n) (j : Fin m) (a : Log n m) :=
  ∀ t, i.val < t → t ≤ n →
    |p.share i j a t - slack p.A i| ≤ 4*precision * slack p.A i

theorem Success.sound (h : p.Success a) (i : Fin n) :
    Sound p.A (pool p.ρ a i.val i) (a i) i := h.played i i.isLt

theorem Success.unchanged (h : p.Success a) (off : j ∉ p.A i) :
    p.board a (i.val+1) j = p.board a i.val j := by
  rw [p.board_step]
  simp [next,(h.sound i).hole off,move]

theorem Success.share_eq (h : p.Success a) (i : Fin n) (j : Fin m) (t : ℕ) :
    p.share i j a t =
      hits ((p.board a t j).live i) (free (a i)) * (((p.board a t j).live i).card:ℝ)⁻¹ := by
  let T := (p.board a t j).live i
  unfold share loadAt load
  dsimp only [value,weights,of_apply]
  rw [← sum_mul,index_sum (h.sound i) (fun y => bit (y ∈ T)),bit_sum,inter_comm]
  rfl

theorem close_to_slack (s : LateStep p q i) {x : ℝ}
    (h : |x - slack p.A i| ≤ 4*precision * slack p.A i) : x ≤ 2 * slack p.A i := by
  have p := s.initial.slack
  unfold precision at h
  linarith [(abs_le.mp h).2]

end Run

namespace Calibrated

variable (w : Calibrated p q P)
include w

theorem share_tail (s : Restricted p q i) (off : j ∉ p.A i) :
    p.P.pr (fun a => p.Success a ∧ ¬ p.shareGood i j a) ≤
      failure p.z + (n+1:ℝ)*failure p.z := by
  let τ := slack p.A i
  let E (t : ℕ) := p.loadFail (i.val+1) t i (fun _ _ => j) (index p.A i)
    (p.b n) (2*τ)
  have small : 0 ≤ 2*τ := by unfold τ; linarith [s.initial.slack]
  have up : 2*τ ≤ 2 := by unfold τ; linarith [slack_le p.A i]
  have other : p.P.pr (fun a => ∃ t ∈ range (n+1), i.val < t ∧ E t a) ≤
      (n+1:ℝ)*failure p.z := by
    have one (t : ℕ) (ht : t ∈ range (n+1)) :
        p.P.pr (fun a => i.val < t ∧ E t a) ≤ failure p.z := by
      by_cases go : i.val < t
      · have le := Nat.le_of_lt_succ (mem_range.mp ht)
        exact (p.P.pr_mono (fun _ h => h.2)).trans (Run.horizontal
          ((w.horizon n le_rfl).shorten le) go i j (index_frozen _ _) (index_inj _ _) small up)
      · simpa [Law.pr,go,failure] using (Real.exp_pos (-40*p.z)).le
    exact ((p.P.union_bound (range (n+1)) (fun t a => i.val < t ∧ E t a)
      (fun _ h => h)).trans (sum_le_sum one)).trans_eq (by simp)
  refine le_trans (p.P.union_two ?_) (add_le_add (w.initial s.toLateStep j) other)
  rintro a ⟨ha,bad⟩
  by_contra! no
  have init : |p.share i j a (i.val+1) - τ| ≤ 3*precision*τ := by
    rw [ha.share_eq,ha.unchanged off]
    exact le_of_not_gt (no.1 ha)
  apply bad
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro low le
    have good : p.loadGood (i.val+1) t i (fun _ _ => j) (index p.A i) (2*τ) a :=
      ⟨p.restrict ha.history le,fun u hu h =>
        Run.close_to_slack s.toLateStep (ih u.val hu h (hu.le.trans le))⟩
    have step : |p.share i j a t - p.share i j a (i.val+1)| ≤ precision*τ := by
      refine le_trans (le_of_not_ge ?_) s.left
      exact fun high => no.2 t (mem_range.mpr (Nat.lt_succ_of_le le)) low ⟨good,high⟩
    have tri := abs_sub_le (p.share i j a t) (p.share i j a (i.val+1)) τ
    change |p.share i j a t - τ| ≤ 4*precision*τ
    linarith

end Calibrated
end RotaPacking.Main
