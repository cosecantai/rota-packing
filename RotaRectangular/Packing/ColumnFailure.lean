module

public import RotaRectangular.Packing.EarlyColumn

/-! Probability of a failed early column on actual paths. Resample
the unexposed marks under the reference law, allow the entire replay to
depend on them, and transfer the resulting bound by P12. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 2048
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Main.Local RotaPacking.Column
open RotaAllocation

namespace RotaPacking.Late

variable {n m k k₀ cut : ℕ} {p : Run n m} {d : Scheme n} {a : Log n m}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {δ : ℕ → ℝ}
  {I : Finset (Fin n)} {j : Fin m} {u μ β : ℝ}

def earlyBudget (A : Pattern n m) (I : Finset (Fin n)) (j : Fin m) (μ : ℝ) :=
  earlyCost (Fintype.card ↥(early A I j)) (ground A I j).card (degree A n j) μ

structure ColumnScale (A : Pattern n m) (q : Fin n → ℝ) (d : Scheme n)
    (I : Finset (Fin n)) (j : Fin m) (u μ β : ℝ) (k₀ cut : ℕ) : Prop where
  prob : ∀ i ∈ I, 1-q i = u
  marks : MarkScale u μ (degree A n j) k₀ cut
  nn : 0 ≤ β
  few : 8 * offset (charge A d.h j) n * β ≤ 1
  short : 4 * offset (charge A d.h j) n ≤ degree A n j

variable (w : Calibrated p q P) (s : Scale p q k δ)
  (cells : ∀ i, 0 < d.h i → CellScale p q d k β i)
  (one : 1 ≤ k) (scale : ColumnScale p.A q d I j u μ β k₀ cut)

include w s cells one scale

set_option maxHeartbeats 1000000 in
theorem paint_fail (hit : (law (refKernel p P {j})).w a ≠ 0) :
    (marksLaw P).mean (fun U =>
      (law (pairKernel p d {j} (paint p.A {j} a U))).pr
        (fun z => ¬ column p I j k₀ cut μ (paint p.A {j} a U) (snd z))) ≤
      earlyBudget p.A I j μ := by
  have short : ({j} : Finset (Fin m)).card ≤ k := by simpa using one
  have v : Valid (p.ρ j) (p.board a n j) (degree p.A n j) := by
    have good := (played w s short hit n).valid w.rows j
    rw [degree_eq _ _ (mem_singleton_self j)] at good
    exact good
  let f := paint p.A {j} a
  let Q (U : Sheet n) := law (pairKernel p d {j} (f U))
  let H (U : Sheet n) := supportedHistory (Q U) (observe p.A d j)
  let R := offset (charge p.A d.h j) n
  have freshMarks : Marks (marksLaw P) (fun U => frameMarks (f U)) (fun _ => u)
      (ground p.A I j) :=
    paint_marks w.marks (fun _ he => early_focus (mem_ground.mp he))
      (fun _ he => scale.prob _ (mem_early.mp (mem_ground.mp he)).1) a
  have valid (U : Sheet n) : Valid (p.ρ j) (p.board (f U) n j) (degree p.A n j) := by
    simpa [f] using v
  have rank (U : Sheet n) : (stage p (f U)).rank j = (stage p a).rank j := by
    rw [show f U = _ from rfl,paint_stage]
  let r (U : Sheet n) : ProposalRun ((stage p a).rank j) (Q U) (H U) β R :=
    (columnRun w cells short scale.nn (valid U)).extend.changeRank (rank U)
  have bound := (live_early I v).replay_fail freshMarks scale.marks scale.nn scale.few scale.short Q H r
  refine le_trans ?_ bound
  apply Law.mean_mono
  intro U
  apply (Q U).pr_support
  intro z hz bad
  have eq : (r U).seen R z = (stage p (f U)).props (snd z) j :=
    column_seen w cells short scale.nn (valid U) hz
  erw [eq]
  unfold column markedBases markedRows at bad
  rw [paint_stage,paint_bases] at bad
  rw [show f U = paint p.A {j} a U from rfl,paint_stage]
  exact bad

set_option maxHeartbeats 600000 in
theorem column_failure :
    (outcomeLaw p d).pr (fun x => p.Success x.1 ∧ ¬ column p I j k₀ cut μ x.1 x.2) ≤
      2 * earlyBudget p.A I j μ + Real.exp (-(p.z^3)/2) := by
  have short : ({j} : Finset (Fin m)).card ≤ k := by simpa using one
  let F (a : Log n m) (z : Trace d m) := ¬ column p I j k₀ cut μ a (snd z)
  refine (compare_full w s short _ F ?_).trans ?_
  · intro b z _ _ he
    exact ⟨he.1,fun v same yes => he.2 (from_local he.1 same yes)⟩
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [combined,Law.pr,Law.mean_joint,fresh]
  refine (Law.mean_le _ ?_).trans_eq (Law.mean_const _ _)
  exact fun a hit => paint_fail w s cells one scale hit

end RotaPacking.Late
