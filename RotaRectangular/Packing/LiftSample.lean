module

public import RotaRectangular.Packing.PairKernel
public import RotaRectangular.Packing.ProposalRate

/-! Transport between actual tokens and the copy of the entire row
used as the right index type of a completed stochastic matrix. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaRectangular.TraceBound

namespace RotaPacking.Padded

variable {Y : Type*} [DecidableEq Y] [Fintype Y] {h t : ℕ} {w : ℝ}

def up (y : Option Y) := y.map (allIn Y)

def liftPath (a : Path h (Option Y)) := translate (fun _ => up) a

omit [DecidableEq Y] in
theorem up_inj : Function.Injective (up (Y:=Y)) := by
  intro a b e
  cases a <;> cases b <;> simp [up] at e ⊢
  exact e

omit [DecidableEq Y] in
theorem up_surj : Function.Surjective (up (Y:=Y)) := by
  rintro (_|y)
  · exact ⟨none,rfl⟩
  exact ⟨some y.val,rfl⟩

theorem draw_up (hw : 0 < w) (T : Finset Y) :
    (draw hw T).map up = draw hw (T.map (allIn Y)) := by
  apply Law.extensional
  intro y
  obtain ⟨x,rfl⟩ := up_surj y
  rw [Law.mass_inj _ up_inj]
  cases x <;> simp [up,draw]

omit [DecidableEq Y] in
@[simp] theorem lift_get (a : Path h (Option Y)) (t : ℕ) :
    Seq.get (liftPath a) t = up (Seq.get a t) := by
  by_cases ok : t < h <;> simp [Seq.get,liftPath,translate,ok]
  rfl

theorem lift_seen (a : Path h (Option Y)) (t : ℕ) :
    seen t (liftPath a) = (seen t a).map (allIn Y) := by
  ext y
  change allIn Y y.val ∈ seen t (liftPath a) ↔ allIn Y y.val ∈ _
  rw [mem_map',mem_seen,mem_seen]
  exact exists_congr fun i => and_congr_right fun _ => by
    rw [lift_get]
    cases Seq.get a i <;> simp [up]

theorem sample_up (hw : 0 < w) (T : Finset Y) :
    (sample (h:=h) hw T).map liftPath = sample hw (T.map (allIn Y)) := by
  apply transform
  intro a _ i
  change (transition hw T i.val (Seq.take i.val a)).map up =
    transition hw _ i.val (Seq.take i.val (liftPath a))
  simp only [transition,seen_past,lift_seen,card_map]
  split
  · rw [draw_up,map_sdiff]
  · apply Law.extensional
    intro y
    rw [Law.mass_map,Law.pr,Law.mean_point]
    simp [Law.point,up,eq_comm]

theorem lift_prefix (a b : Path h (Option Y)) :
    liftPath b ∈ fiber (Seq.take t) (liftPath a) ↔ b ∈ fiber (Seq.take t) a := by
  simp only [fiber,mem_filter,mem_univ,true_and,take_iff,lift_get,up_inj.eq_iff]

theorem lift_rate {P : Law (Path h (Option Y))}
    {Q : Law (Path h (Option ↥(univ : Finset Y)))} (e : P.map liftPath = Q)
    (a : Path h (Option Y)) (y : Y) (β : ℝ)
    (bound : Q.localPr (fiber (Seq.take t) (liftPath a))
      (fun b => Seq.get b t = some (allIn Y y)) ≤ β * Q.weight (fiber (Seq.take t) (liftPath a))) :
    P.localPr (fiber (Seq.take t) a) (fun b => Seq.get b t = some y) ≤
      β * P.weight (fiber (Seq.take t) a) := by
  rw [← e,Law.localPr_eq_pr,Law.weight_eq_pr,Law.pr_map,Law.pr_map] at bound
  have eq (b : Path h (Option Y)) :
      Seq.get (liftPath b) t = some (allIn Y y) ↔ Seq.get b t = some y := by
    rw [lift_get]
    cases Seq.get b t <;> simp [up]
  simp only [lift_prefix,eq] at bound
  rw [Law.localPr_eq_pr,Law.weight_eq_pr]
  exact bound

end RotaPacking.Padded
