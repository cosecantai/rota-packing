module

public import RotaRectangular.Packing.Calibration

/-! Excluding the first failure in the main stage. The only hypotheses
are the calibration of the deterministic parameters and the choice of
the row kernel. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular RotaPacking.Seq

namespace RotaPacking.Main

variable {n m : ℕ} {p : Run n m} {a : Log n m}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))}

namespace Run

structure Success (p : Run n m) (a : Log n m) : Prop where
  history : p.history n a
  played : Played p.ρ p.A a n
  control : ∀ i, p.control i a

theorem Success.before (good : p.Success a) (t : ℕ) (ht : t ≤ n) :
    Played p.ρ p.A a t := good.played.restrict ht

def breach (p : Run n m) (i : Fin n) (a : Log n m) :=
  p.history i.val a ∧ ¬ p.control i a

def halt (p : Run n m) (a : Log n m) :=
  ∃ i : Fin n, p.stopped i (Seq.take i.val a) (a i)

end Run

namespace Calibrated

variable (w : Calibrated p q P)
include w

theorem success (ha : p.P.w a ≠ 0) (go : ¬ p.halt a)
    (ok : ¬ ∃ i, p.breach i a) : p.Success a := by
  have valid (t : ℕ) : p.history t a := by
    induction t with
    | zero => exact fun i h => (Nat.not_lt_zero _ h).elim
    | succ t ih =>
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact ih i h
      · subst t
        exact w.check (p.played ha ih go) (by_contra fun bad => ok ⟨i,ih,bad⟩)
  exact ⟨valid n,p.played ha (valid n) go,
    fun i => by_contra fun bad => ok ⟨i,valid i.val,bad⟩⟩

theorem ready_on (h : p.Success a) (i : Fin n) :
    Rule (p.board a i.val) p.A i (q i) (p.b i.val) p.z p.l :=
  w.ready (h.before i.val i.isLt.le) (h.control i)

theorem row_law (h : p.Success a) (i : Fin n) :
    p.K i.val (Seq.take i.val a) =
      draw (D:=p.A i) (L:=fun j => (p.board a i.val j).live i)
        (w.ready_on h i) (P i) := by
  rw [w.kernel,p.board_take,policy_eq (w.ready_on h i)]

theorem breach_bound (i : Fin n) :
    p.P.pr (p.breach i) ≤ 5 * Real.exp (-38*p.z) := by
  have r := w.current i
  have cap := r.order
  have h := Real.one_le_exp_iff.mpr r.pos.le
  have le : (i.val:ℝ)+1 ≤ Real.exp p.z :=
    (show (i.val:ℝ)+1 ≤ n by exact_mod_cast i.isLt).trans cap
  have sq : (n:ℝ) * (i.val+1:ℝ) ≤ Real.exp (2*p.z) := by
    rw [two_mul,Real.exp_add]
    exact mul_le_mul cap le (by positivity) (Real.exp_pos _).le
  refine (Run.control_tail r).trans ?_
  have fac : 2*((n:ℝ)*(i.val+1))+1 ≤ 5*Real.exp (2*p.z) := by
    linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 2*p.z by linarith [r.pos])]
  have x := mul_le_mul_of_nonneg_right fac (Real.exp_pos (-40*p.z)).le
  rw [mul_assoc 5,← Real.exp_add,show 2*p.z+ -40*p.z = -38*p.z by ring] at x
  unfold failure
  linarith

theorem success_tail : p.P.pr (fun a => ¬ p.Success a) ≤ Real.exp (-36*p.z) := by
  have r := w.horizon n le_rfl
  have z := r.log
  have fail : p.P.pr (fun a => ∃ i, p.breach i a) ≤ n*(5*Real.exp (-38*p.z)) := by
    refine ((p.P.union_bound univ p.breach (fun _ h =>
      by obtain ⟨i,hi⟩ := h; exact ⟨i,mem_univ _,hi⟩)).trans
      (sum_le_sum (fun i _ => w.breach_bound i))).trans_eq (by simp)
  refine (p.P.pr_support (V:=fun a => p.halt a ∨ ∃ i, p.breach i a) ?_).trans
    (((p.P.union_two (fun _ h => h)).trans (add_le_add p.stopped_tail fail)).trans ?_)
  · intro a ha bad
    by_contra! no
    exact bad (w.success ha no.1 (not_exists.mpr no.2))
  · unfold exceptional
    have low : Real.exp (-80*p.z) ≤ Real.exp (-38*p.z) := Real.exp_le_exp.mpr (by linarith)
    have ex : 6 ≤ Real.exp p.z := by linarith [Real.add_one_le_exp p.z]
    calc
      _ ≤ n*(6*Real.exp (-38*p.z)) := by
        linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) n)]
      _ ≤ Real.exp p.z * (Real.exp p.z * Real.exp (-38*p.z)) := by
        exact mul_le_mul r.order (mul_le_mul_of_nonneg_right ex (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

end Calibrated
end RotaPacking.Main
