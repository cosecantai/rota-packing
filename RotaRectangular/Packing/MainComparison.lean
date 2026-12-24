module

public import RotaRectangular.Packing.LocalCost

/-! P12 for actual paths of the main rule. The test may retain further
random postprocessing. Its reference version can also inspect the full
local path and the order of its conditional replay. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking.Main.Local

variable {n m k : ℕ} {p : Run n m} {a b : Log n m} {i : Fin n} {T : Finset (Fin m)}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}
  (w : Calibrated p q P)

include w

theorem step_seen (hb : p.P.w b ≠ 0) (h : p.Success b) (T : Finset (Fin m)) (i : Fin n) :
    (refKernel p P T i.val (Seq.take i.val (project p.A T b))).w
      (project p.A T b i) ≠ 0 := by
  obtain ⟨valid,eq⟩ := aligned (compatible h T i)
  rw [ref_at,eq]
  apply projection_support (h.sound i) (subset_active p.A T i) _
    (live w valid T) (allowed w valid (p.support hb i))
  intro j
  rw [lists,p.board_take]
  rfl

theorem agreement (hb : p.P.w b ≠ 0) (h : p.Success b) (T : Finset (Fin m)) :
    Replay.Agrees p.K (refKernel p P T) (replay p T) (factor p P T)
      (project p.A T b) b := by
  apply Replay.agree_steps
  intro t ht
  let i : Fin n := ⟨t,ht⟩
  have step := step_seen w hb h T i
  refine ⟨compatible h T i,?_,?_,?_,rfl⟩
  · exact Or.inr (by simpa [Seq.get,ht] using (h.sound i).success)
  · simp [π,rangeAt,project,Seq.get,ht]
  · simpa [Seq.get,ht,i] using step

variable (s : Scale p q k δ) (short : T.card ≤ k)
include s short

theorem compare (E : Log n m → Prop) (F : Log n m × Log n m → Prop)
    (test : ∀ a, p.P.w a ≠ 0 → E a → p.Success a ∧ F (project p.A T a,a)) :
    p.P.pr E ≤ 2 * (joint p P T).pr F + Real.exp (-(p.z^3)/2) := by
  refine Replay.compare (close w s short) s.big s.tiny s.budget E F (project p.A T) ?_
  intro b hb he
  exact ⟨agreement w hb (test b hb he).1 T,(test b hb he).2⟩

theorem compare_post {X : Type*} [Fintype X] (K : Log n m → Law X)
    (E : Log n m × X → Prop) (F : (Log n m × Log n m) × X → Prop)
    (test : ∀ a x, p.P.w a ≠ 0 → E (a,x) → p.Success a ∧ F ((project p.A T a,a),x)) :
    (p.P.joint K).pr E ≤
      2 * ((joint p P T).joint (fun a => K a.2)).pr F + Real.exp (-(p.z^3)/2) := by
  refine Replay.compare_post (close w s short) s.big s.tiny s.budget
    K E F (project p.A T) ?_
  intro b x hb he
  exact ⟨agreement w hb (test b x hb he).1 T,(test b x hb he).2⟩

theorem compare_local (E : Log n m → Prop) (F : Log n m → Prop)
    (test : ∀ a, p.P.w a ≠ 0 → E a → p.Success a ∧ F (project p.A T a)) :
    p.P.pr E ≤ 2 * (law (refKernel p P T)).pr F + Real.exp (-(p.z^3)/2) := by
  have e := compare w s short E (fun x => F x.1) test
  simpa [joint,Replay.joint,Law.pr,Law.mean_joint] using e

end RotaPacking.Main.Local
