module

public import RotaRectangular.Packing.Mask
public import RotaRectangular.Packing.MainComparison

/-! Given a local main path, replay all main choices and all proposal
rows in an interleaved order. For events using only the selected
columns, the resulting law gives the P12 comparison. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 512
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking.Late

variable {n m k : ℕ} {p : Run n m} {d : Scheme n} {a b : Log n m}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {δ : ℕ → ℝ} {T : Finset (Fin m)}

abbrev Full (d : Scheme n) (m : ℕ) := Log n m × Book d.h m
abbrev Step (d : Scheme n) (m : ℕ) := Frame n m × Action d.h m
abbrev Trace (d : Scheme n) (m : ℕ) := Path n (Step d m)

def stage (p : Run n m) (a : Log n m) : Stage n m := ⟨p.A,p.ρ,p.board a n⟩

def usable (p : Run n m) (b : Log n m) (i : Fin n) : Finset (Fin n) := by
  classical
  exact if p.Earlier i (Seq.take i.val b) then free (b i) else ∅

def outcomeLaw (p : Run n m) (d : Scheme n) :=
  p.P.joint fun b => (stage p b).post d (usable p b)

def pairKernel (p : Run n m) (d : Scheme n) (T : Finset (Fin m)) (a : Log n m) :=
  combine (Replay.replay (Local.replay p T) a)
    (fun b => (stage p a).kernel d (usable p b))

def combined (p : Run n m) (P : Fin n → Law (Finset (Fin n))) (d : Scheme n)
    (T : Finset (Fin m)) :=
  (law (refKernel p P T)).joint fun a => law (pairKernel p d T a)

theorem usable_success (ok : p.Success b) (i : Fin n) : usable p b i = free (b i) := by
  simp [usable,ok.prefix i]

theorem agrees (ok : p.Success b) (T : Finset (Fin m)) :
    (stage p b).agrees (stage p (project p.A T b)) T :=
  ⟨rfl,rfl,fun _ hj => (projected ok.played hj).symm⟩

theorem causal (p : Run n m) (C : Stage n m) (d : Scheme n) :
    Seq.causal (fun b => C.kernel d (usable p b)) := by
  intro t ht a b eq
  let i : Fin n := ⟨t,ht⟩
  have past := take_mono (Nat.le_succ t) eq
  have now : a i = b i := by simpa [Seq.get,ht,i] using take_iff.mp eq t (Nat.lt_succ_self _)
  have same : usable p a i = usable p b i := by
    unfold usable
    rw [show Seq.take i.val a = Seq.take i.val b from past,now]
  funext z
  change C.kernel d _ i.val z = C.kernel d _ i.val z
  rw [Stage.kernel_at,Stage.kernel_at,same]

theorem interleaved (p : Run n m) (d : Scheme n) (T : Finset (Fin m)) (a : Log n m) :
    ((law (Replay.replay (Local.replay p T) a)).joint
      (fun b => (stage p a).post d (usable p b))).map Seq.zip =
        law (pairKernel p d T a) := interleave _ _ (causal p _ _)

theorem combined_pr (p : Run n m) (P : Fin n → Law (Finset (Fin n))) (d : Scheme n)
    (T : Finset (Fin m)) (F : Log n m → Trace d m → Prop) :
    (combined p P d T).pr (fun x => F x.1 x.2) =
      (Local.joint p P T).mean (fun x =>
        ((stage p x.1).post d (usable p x.2)).pr (fun z => F x.1 (Seq.zip (x.2,z)))) := by
  rw [Law.pr,combined,Law.mean_joint,Local.joint,Replay.joint,Law.mean_joint]
  apply Law.mean_congr
  intro a _
  rw [← interleaved,Law.mean_map,Law.mean_joint]
  rfl

theorem compare_full (w : Calibrated p q P) (s : Scale p q k δ) (short : T.card ≤ k)
    (E : Full d m → Prop) (F : Log n m → Trace d m → Prop)
    (test : ∀ b z, p.P.w b ≠ 0 → ((stage p b).post d (usable p b)).w z ≠ 0 →
      E (b,z) → p.Success b ∧
        ∀ v, mask T v = mask T z → F (project p.A T b) (Seq.zip (b,v))) :
    (outcomeLaw p d).pr E ≤
      2 * (combined p P d T).pr (fun x => F x.1 x.2) + Real.exp (-(p.z^3)/2) := by
  let K := fun b => (stage p b).post d (usable p b)
  let G (x : Log n m × Log n m) (v : Book d.h m) :=
    p.Success x.2 ∧ x.1 = project p.A T x.2 ∧
      ∀ y, mask T y = v → F x.1 (Seq.zip (x.2,y))
  let E' (x : Full d m) := E x ∧ (K x.1).w x.2 ≠ 0
  let G' (x : (Log n m × Log n m) × Book d.h m) := G x.1 (mask T x.2)
  have le : (outcomeLaw p d).pr E ≤ (p.P.joint K).pr E' := by
    apply Law.pr_support
    intro x hx he
    exact ⟨he,fun no => hx (mul_eq_zero_of_right _ no)⟩
  have cmp := compare_post w s short K E' G' (by
    intro b z hb he
    obtain ⟨ok,yes⟩ := test b z hb he.2 he.1
    exact ⟨ok,ok,rfl,yes⟩)
  refine le.trans (cmp.trans ?_)
  rw [combined_pr]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Law.pr,Law.mean_joint]
  apply Law.mean_mono
  rintro ⟨a,b⟩
  change (K b).pr (fun v => G (a,b) (mask T v)) ≤ _
  by_cases good : p.Success b ∧ a = project p.A T b
  · obtain ⟨ok,rfl⟩ := good
    rw [← Law.pr_map _ (mask T) (G (_,b)),(agrees ok T).post d _,Law.pr_map]
    exact Law.pr_mono _ fun z h => h.2.2 z rfl
  · have none (v) : ¬ G (a,b) (mask T v) := fun h => good ⟨h.1,h.2.1⟩
    simp only [Law.pr,bit_no (none _),Law.mean_const]
    exact Law.mean_nn _ fun _ => bit_nn _

end RotaPacking.Late
