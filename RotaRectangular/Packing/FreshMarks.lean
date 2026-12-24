module

public import RotaRectangular.Packing.Interleave

/-! Refresh the marks in every row where all selected columns are holes.
This does not change any choices, even on a fixed local path. The
resulting path has the same law as the original reference path. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking.Main.Local

variable {n m : ℕ} {p : Run n m} {D T : Finset (Fin m)}

abbrev Sheet (n : ℕ) := Fin n → Finset (Fin n)

def refresh (D : Finset (Fin m)) (x : Frame n m × Finset (Fin n)) : Frame n m :=
  if D = ∅ then (x.2,x.1.2) else x.1

def paint (A : Pattern n m) (T : Finset (Fin m)) (a : Log n m) (U : Sheet n) : Log n m :=
  fun i => refresh (focus A T i) (a i,U i)

@[simp] theorem paint_choice (A : Pattern n m) (T : Finset (Fin m))
    (a : Log n m) (U : Sheet n) (i : Fin n) :
    (paint A T a U i).2 = (a i).2 := by simp [paint,refresh]; split <;> rfl

theorem paint_coins {A : Pattern n m} {T : Finset (Fin m)} (a : Log n m) (U : Sheet n)
    {i : Fin n} (empty : focus A T i = ∅) : (paint A T a U i).1 = U i := by
  simp [paint,refresh,empty]

@[simp] theorem paint_board (p : Run n m) (T : Finset (Fin m))
    (a : Log n m) (U : Sheet n) (t : ℕ) :
    p.board (paint p.A T a U) t = p.board a t := by
  funext j
  exact state_eq _ _ fun i _ => by rw [paint_choice]

theorem refresh_law (L : ↥D → Finset (Fin n)) (P : Law (Finset (Fin n))) :
    ((localRow L P).joint (fun _ => P)).map (refresh D) = localRow L P := by
  apply Law.extensional
  intro r
  rw [Law.mass_map,Law.pr,Law.mean_joint]
  by_cases empty : D = ∅
  · rw [empty_row empty,Law.mean_map]
    simp [refresh,empty,blank,Law.mass_map,Law.pr]
  · simp [refresh,empty,← Law.pr_singleton,Law.pr]

def marksLaw (P : Fin n → Law (Finset (Fin n))) :=
  Law.independent (X:=fun _ : Fin n => Finset (Fin n)) P

theorem paints (p : Run n m) (P : Fin n → Law (Finset (Fin n))) (T : Finset (Fin m)) :
    let Q := law (refKernel p P T)
    (Q.joint (fun _ => marksLaw P)).map (fun x => paint p.A T x.1 x.2) = Q := by
  let R := refKernel p P T
  let K := combine R (fun _ => streamLaw P)
  let f (i : Fin n) := refresh (n:=n) (focus p.A T i)
  have h : (law K).map (translate f) = law R := by
    apply transform
    intro x _ i
    have live : lists p T i (Seq.take i.val (translate f x)) = lists p T i (Seq.take i.val (fst x)) := by
      have e : translate f x = paint p.A T (fst x) (snd x) := rfl
      rw [lists,lists,p.board_take,p.board_take,e,paint_board]
    unfold K combine R
    rw [fst_take,ref_at,ref_at,live]
    simp only [Seq.stream_at]
    exact refresh_law _ _
  have sync : ((law R).joint (fun _ => marksLaw P)).map zip = law K := by
    unfold marksLaw
    rw [← stream_result]
    exact simultaneous ..
  rw [← sync] at h
  apply Law.extensional
  intro a
  have e := congrArg (fun W => Law.w W a) h
  simp only [Law.mass_map,Law.pr_map] at e
  rw [Law.mass_map]
  exact e

theorem fresh (p : Run n m) (P : Fin n → Law (Finset (Fin n))) (T : Finset (Fin m))
    (F : Log n m → ℝ) :
    (law (refKernel p P T)).mean F =
      (law (refKernel p P T)).mean (fun a =>
        (marksLaw P).mean (fun U => F (paint p.A T a U))) := by
  have e := congrArg (fun W => Law.mean W F) (paints p P T).symm
  simpa only [Law.mean_map,Law.mean_joint] using e

end RotaPacking.Main.Local
