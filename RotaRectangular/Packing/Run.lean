module

public import RotaRectangular.Packing.Cutoff

/-! Data for a main-stage run. The only stochastic assumption used at a
step is the field of one-step estimates on its incoming prefix. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Seq

namespace RotaPacking.Main

structure Run (n m : ℕ) where
  A : Pattern n m
  ρ : Ranks n m
  K : Kernel n (Frame n m)
  b : ℕ → ℝ
  ε : ℕ → ℝ
  z : ℝ
  c : ℝ
  l : ℕ

variable {n m s t T : ℕ} {X : Type} {a : Log n m}

def Frozen (s : ℕ) (f : Log n m → X) := ∀ a : Log n m, ∀ t ≥ s, f (Seq.take t a) = f a

theorem fixed (s : ℕ) (x : X) : Frozen (n:=n) (m:=m) s (fun _ => x) :=
  fun _ _ _ => rfl

namespace Run

variable (p : Run n m)

def P := law p.K
def board (a : Log n m) (t : ℕ) := state p.ρ a t

def check (i : Fin n) (a : Log n m) :=
  Field p.A p.ρ (p.board a i.val) (degree p.A i.val) i (p.K i.val a)
    (p.b i.val) (exceptional p.z) (p.ε i.val) p.l

def history (T : ℕ) (a : Log n m) :=
  ∀ i : Fin n, i.val < T → p.check i (Seq.take i.val a)

abbrev Budget (T : ℕ) (B : ℝ) := Window n T p.b p.ε p.z p.c B p.l

@[simp] theorem board_take (a : Log n m) (t : ℕ) :
    p.board (Seq.take t a) t = p.board a t := state_take ..

theorem board_step (a : Log n m) (i : Fin n) :
    p.board a (i.val+1) = next p.ρ (p.board a i.val) i (a i) :=
  funext (state_step _ _ _)

theorem support (ha : p.P.w a ≠ 0) (i : Fin n) :
    (p.K i.val (Seq.take i.val a)).w (a i) ≠ 0 := local_support ha i

theorem restrict (h : p.history T a) (le : t ≤ T) : p.history t a :=
  fun i hi => h i (hi.trans_le le)

theorem before (h : p.history T a) (i : Fin n) (hi : i.val < T) :
    Field p.A p.ρ (p.board a i.val) (degree p.A i.val) i (p.K i.val (Seq.take i.val a))
      (p.b i.val) (exceptional p.z) (p.ε i.val) p.l := by
  simpa [check] using h i hi

def stopped (i : Fin n) (a : Log n m) (x : Frame n m) :=
  p.check i a ∧ x.2.1 = false

theorem stopped_tail (p : Run n m) :
    p.P.pr (fun a => ∃ i : Fin n, p.stopped i (Seq.take i.val a) (a i)) ≤ n*exceptional p.z := by
  let E : Command n (Frame n m) Prop := fun t a x => ∃ h : t < n, p.stopped ⟨t,h⟩ a x
  have step (t : ℕ) (ht : t < n) (a) : (p.K t a).pr (E t a) ≤ exceptional p.z := by
    by_cases go : p.check ⟨t,ht⟩ a
    · exact ((p.K t a).pr_mono (fun x h => by obtain ⟨_,_,bad⟩ := h; exact bad)).trans go.rate.stopped
    · have no (x) : ¬ E t a x := fun ⟨_,ok,_⟩ => go ok
      simpa [Law.pr,no,exceptional] using (Real.exp_pos (-80*p.z)).le
  refine le_trans (p.P.pr_mono ?_) (steps_bad p.K E le_rfl step)
  rintro a ⟨i,h⟩
  exact ⟨i.val,i.isLt,i.isLt,by simpa [Seq.get] using h⟩

theorem played (ha : p.P.w a ≠ 0) (h : p.history T a)
    (nostop : ¬ ∃ i : Fin n, p.stopped i (Seq.take i.val a) (a i)) : Played p.ρ p.A a T := by
  intro i hi
  rcases (p.before h i hi).rate.support (a i) (p.support ha i) with bad|success
  · exact False.elim (nostop ⟨i,h i hi,bad.1⟩)
  · exact success

end Run
end RotaPacking.Main
