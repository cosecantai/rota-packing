module

public import RotaRectangular.Packing.LateBounds

/-! P16 for a specified proposal cell in the interleaved law.
The main history is observed before the current frame, including on
paths where a later check fails. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 512
open Finset RotaPacking.Main RotaPacking.Main.Local RotaPacking.Seq RotaRectangular.TraceBound

namespace RotaPacking.Late

variable {n m k : ℕ} {p : Run n m} {d : Scheme n} {a b : Log n m}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ}
  {T : Finset (Fin m)} {i : Fin n} {j : Fin m} {β : ℝ} {z : Trace d m}

theorem trace_support (hit : (law (pairKernel p d T a)).w z ≠ 0) :
    ((stage p a).post d (usable p (fst z))).w (snd z) ≠ 0 := by
  rw [← interleaved,← zip_split z,Law.mass_inj _ zip_inj] at hit
  exact fun no => hit (mul_eq_zero_of_right _ no)

theorem trace_clean (hit : (law (pairKernel p d T a)).w z ≠ 0) (j : Fin m) :
    (stage p a).clean (snd z) (usable p (fst z)) j :=
  Stage.post_clean (trace_support hit) j

theorem usable_put (p : Run n m) (b : Log n m) (i : Fin n) (x : Frame n m) :
    usable p (put (Seq.take i.val b) i.val x) i =
      @ite _ (p.Earlier i (Seq.take i.val b)) (Classical.propDecidable _) (free x) ∅ := by
  classical
  have e : Seq.take i.val (Seq.take i.val b) = Seq.take i.val b := by
    funext y
    by_cases h : y.val < i.val <;> simp [Seq.take,h]
  rw [usable,take_put _ _ i.isLt,e]
  simp [put]

theorem marginal (p : Run n m) (d : Scheme n) (T : Finset (Fin m))
    (a : Log n m) (z : Trace d m) (hole : j ∈ holesAt p.A i) :
    ((pairKernel p d T a i.val (Seq.take i.val z)).map (fun x => x.2 i j)) =
      @ite _ (p.Earlier i (Seq.take i.val (fst z))) (Classical.propDecidable _)
        (cell (d.pos i) (d.h i) (Replay.replay (Local.replay p T) a i.val
          (Seq.take i.val (fst z))) (((stage p a).prior (snd z) j i).live i))
        (Padded.sample (d.pos i) ∅) := by
  classical
  apply Law.extensional
  intro v
  rw [Law.mass_map,pairKernel,combine,fst_take,snd_take,Law.pr,Law.mean_joint]
  simp only [Stage.kernel_at,Stage.row_take,usable_put]
  have eq (V : Finset (Fin n)) :
      ((stage p a).row d (snd z) i V).mean (fun y => bit (y i j = v)) =
        (Padded.sample (d.pos i) (((stage p a).prior (snd z) j i).live i ∩ V)).w v := by
    exact ((stage p a).row_cell d (snd z) i V ⟨j,hole⟩ (fun y => y = v)).trans
      (Law.pr_singleton _ _)
  simp_rw [eq]
  split
  · rfl
  · simp

theorem stopped {Y : Type*} [Fintype Y] [DecidableEq Y] {w : ℝ}
    (hw : 0 < w) (h : ℕ) (nn : 0 ≤ β) : Cap (Padded.sample (h:=h) (Y:=Y) hw ∅) β := by
  intro t ht a y
  rw [Law.localPr_eq_pr]
  refine le_trans ?_ (mul_nonneg nn (Law.weight_nn _ _))
  rw [Law.pr,← (Padded.sample (h:=h) (Y:=Y) hw ∅).mean_const 0]
  apply Law.mean_le
  intro b hit
  apply le_of_eq
  apply bit_no
  intro yes
  exact notMem_empty _ (mem_sdiff.mp (Padded.supported_step hit ht yes.2).2).1

theorem pair_cap (w : Calibrated p q P) (s : CellScale p q d k β i)
    (short : T.card ≤ k) (nn : 0 ≤ β) (hole : j ∈ holesAt p.A i)
    (a : Log n m) (z : Trace d m) :
    Cap ((pairKernel p d T a i.val (Seq.take i.val z)).map (fun x => x.2 i j)) β := by
  rw [marginal p d T a z hole]
  split
  · rename_i earlier
    exact valid_cell w s short earlier a _
  · exact stopped _ _ nn

end RotaPacking.Late
