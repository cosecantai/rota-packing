module

public import RotaRectangular.Packing.LateStart

/-! Lifting the one-row dummy concentration estimate to the actual
random prefix of the main run. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Column RotaPacking.Seq

namespace RotaPacking.Main

variable {n m t : ℕ} {p : Run n m} {a : Log n m} {i : Fin n} {j : Fin m}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))}

theorem Played.known {ρ : Ranks n m} {A : Pattern n m} (h : Played ρ A a t) :
    Played ρ A (Seq.take t a) t := by
  intro i hi
  have e : Seq.take t a i = a i := by simp [Seq.take,hi]
  have eq : state ρ (Seq.take t a) i.val = state ρ a i.val := by
    apply Main.known
    refine take_iff.mpr fun j hj => ?_
    simp [get_take,hj.trans hi]
  rw [e]
  unfold pool
  rw [eq]
  exact h i hi

namespace Run

def Earlier (p : Run n m) (i : Fin n) (a : Log n m) :=
  Played p.ρ p.A a i.val ∧ p.control i a

theorem Success.prefix (h : p.Success a) (i : Fin n) : p.Earlier i (Seq.take i.val a) := by
  refine ⟨(h.before i.val i.isLt.le).known,?_⟩
  simpa [Run.control,Run.operator,Run.amount] using h.control i

theorem localized {v : ℝ} (p : Run n m) (i : Fin n) (E : Log n m → Frame n m → Prop)
    (nn : 0 ≤ v) (bound : ∀ a, p.Earlier i a → (p.K i.val a).pr (E a) ≤ v) :
    p.P.pr (fun a => p.Success a ∧ E (Seq.take i.val a) (a i)) ≤ v := by
  let C : Command n (Frame n m) Prop := fun _ a x => p.Earlier i a ∧ E a x
  have bd (a : Log n m) : (p.K i.val a).pr (C i.val a) ≤ v := by
    by_cases good : p.Earlier i a
    · exact ((p.K i.val a).pr_mono (fun _ h => h.2)).trans (bound a good)
    · simpa [Law.pr,C,good] using nn
  refine le_trans (p.P.pr_mono ?_) (step_bad p.K C i.isLt bd)
  intro a h
  exact ⟨h.1.prefix i,by simpa [Seq.get] using h.2⟩

end Run

def slack (A : Pattern n m) (i : Fin n) := 1 - fraction n (A i)

structure LateStep (p : Run n m) (q : Fin n → ℝ) (i : Fin n) : Prop where
  late : q i = 1
  initial : Initial (p.b i.val) p.z (slack p.A i)
  load : deviation p.c p.z (p.b i.val) 1 ≤ precision * slack p.A i

theorem LateStep.room (s : LateStep p q i) : (p.A i).card < n := by
  have h := s.initial.slack
  unfold slack fraction at h
  have np : 0 < (n:ℝ) := by exact_mod_cast i.isLt.pos
  exact_mod_cast (div_lt_one np).mp (sub_pos.mp h)

namespace Calibrated

variable (w : Calibrated p q P)
include w

theorem step_tail (s : LateStep p q i) (j : Fin m)
    (h : p.Earlier i a) :
    (p.K i.val a).pr (firstError (slack p.A i) ((p.board a i.val j).live i)) ≤ failure p.z := by
  have r := w.ready h.1 h.2
  have bal := w.balanced h.1 h.2
  have marks := w.marks i
  rw [s.late] at marks
  rw [w.kernel,policy_eq r]
  refine initial_tail (D:=p.A i) (L:=fun j => (p.board a i.val j).live i) s.initial r (bal.pass_all s.late) marks s.room ?_ _ ?_
  · intro y
    have t := w.current i
    have le := (h.2.2 y).trans
      ((deviation_le t.pos.le t.rank (fraction_le t.width (p.A i))).trans s.load)
    unfold slack
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact le
  · rw [(w.valid h.1 j).size]
    exact (w.ranks i j).1

theorem initial (s : LateStep p q i) (j : Fin m) :
    p.P.pr (fun a => p.Success a ∧
      firstError (slack p.A i) ((p.board a i.val j).live i) (a i)) ≤ failure p.z := by
  have e := p.localized i
    (fun a => firstError (slack p.A i) ((p.board a i.val j).live i))
    (Real.exp_pos _).le (fun _ => w.step_tail s j)
  simpa [failure] using e

end Calibrated
end RotaPacking.Main
