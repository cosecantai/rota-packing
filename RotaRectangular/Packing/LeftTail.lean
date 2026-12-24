module

public import RotaRectangular.Packing.Removed

/-! Probability of an excessive loss of free tokens at one late hole.
All earlier contractions at that column are known before the current
replay frame. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 2048
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking.Late

variable {n m k t : ℕ} {p : Run n m} {d : Scheme n} {o : Fin n}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {δ : ℕ → ℝ} {r B : ℝ}

def within (A : Pattern n m) (d : Scheme n) (B : ℝ) :=
  ∀ j, (offset (charge A d.h j) n:ℝ) ≤ B

def leftError (p : Run n m) (d : Scheme n) (r : ℝ) (o : Fin n) (j : Fin m)
    (a : Log n m) (z : Trace d m) :=
  p.Earlier o (Seq.take o.val (fst z)) ∧
    slack p.A o*r/1000 < hits ((stage p a).removed (snd z) o j) (free (fst z o))

theorem frame_pr (p : Run n m) (d : Scheme n) (T : Finset (Fin m)) (a : Log n m)
    (z : Trace d m) (o : Fin n) (E : Frame n m → Prop) :
    (pairKernel p d T a o.val z).pr (fun x => E x.1) =
      (Replay.replay (Local.replay p T) a o.val (fst z)).pr E := by
  simp [pairKernel,combine,Law.pr,Law.mean_joint]

variable (w : Calibrated p q P) (s : LateStep p q o) (rp : 0 < r)
  (budget : within p.A d B) (pay : (t : ℝ) ≤ slack p.A o*r/2000) (size : t ≤ p.l)
include w s rp budget pay size

theorem left_local (a : Log n m) (j : Fin m) :
    (law (pairKernel p d {j} a)).pr (leftError p d r o j a) ≤ (36000*B/r)^t := by
  let K := pairKernel p d {j} a
  let E : Command n (Step d m) Prop := fun _ z x =>
    p.Earlier o (fst z) ∧ slack p.A o*r/1000 <
      hits ((stage p a).removed (snd z) o j) (free x.1)
  have bp := (Nat.cast_nonneg _).trans (budget j)
  have step (z : Trace d m) : (K o.val z).pr (E o.val z) ≤ (36000*B/r)^t := by
    by_cases good : p.Earlier o (fst z)
    · have sp := s.initial.slack
      let L := (stage p a).removed (snd z) o j
      let c := slack p.A o*r/2000
      have cp : 0 < c := by unfold c; positivity
      have le := valid_loss w s (show ({j} : Finset (Fin m)).card+t ≤ p.l+1 by
        rw [card_singleton]; omega) good cp a L
      have small : (L.card:ℝ) ≤ B :=
        (Nat.cast_le.mpr ((stage p a).removed_le (snd z) o j)).trans (budget j)
      rw [← frame_pr p d {j} a z o (fun x => c+t ≤ hits L (free x))] at le
      refine ((Law.pr_mono _ ?_).trans le).trans ?_
      · intro x hx
        exact le_trans (show c+t ≤ slack p.A o*r/1000 by unfold c; linarith) hx.2.le
      · apply pow_le_pow_left₀ (by positivity)
        refine le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right small (by positivity)) cp.le) ?_
        unfold c
        exact le_of_eq (by field_simp; ring)
    · simp [E,good,Law.pr]
      positivity
  refine le_trans (Law.pr_mono _ ?_) (step_bad K E o.isLt step)
  intro z h
  simpa [Seq.read,E,Seq.get,leftError,fst,snd] using h

theorem left_tail (scale : Scale p q k δ) (one : 1 ≤ k) (j : Fin m) :
    (outcomeLaw p d).pr (fun x => p.Success x.1 ∧
      slack p.A o*r/1000 < hits ((stage p x.1).removed x.2 o j) (free (x.1 o))) ≤
      2 * (36000*B/r)^t + Real.exp (-(p.z^3)/2) := by
  have short : ({j} : Finset (Fin m)).card ≤ k := by simpa using one
  refine (compare_full w scale short _ (leftError p d r o j) ?_).trans ?_
  · intro b z _ _ h
    refine ⟨h.1,fun v eq => ⟨h.1.prefix o,?_⟩⟩
    change _ < hits ((stage p (project p.A {j} b)).removed v o j) (free (b o))
    rw [Stage.removed_project h.1 eq (mem_singleton_self _) o]
    exact h.2
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [combined,Law.pr,Law.mean_joint]
  refine (Law.mean_mono _ ?_).trans_eq (Law.mean_const _ _)
  exact fun a => left_local w s rp budget pay size a j

end RotaPacking.Late
