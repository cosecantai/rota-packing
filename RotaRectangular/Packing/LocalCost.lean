module

public import RotaRectangular.Packing.Reference

/-! Relative error for one step of the actual packing law. The marginal
cost includes averaging over the early coin tests and the collision
probability of the raw local tuple. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.LocalDraw

namespace RotaPacking.Main.Local

variable {n m k : ℕ} {p : Run n m} {a b : Log n m} {i : Fin n} {T : Finset (Fin m)}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}

def embed (A : Pattern n m) (T : Finset (Fin m)) (i : Fin n) :
    ↥(focus A T i) → ↥(A i) := fun j => ⟨j.val,subset_active A T i j.property⟩

theorem embed_inj (A : Pattern n m) (T : Finset (Fin m)) (i : Fin n) :
    Function.Injective (embed A T i) :=
  fun _ _ h => Subtype.ext (congrArg (fun j : ↥(A i) => j.val) h)

variable (w : Calibrated p q P)
include w

theorem live (h : p.Earlier i a) (T : Finset (Fin m)) (j : ↥(focus p.A T i)) :
    (lists p T i a j).Nonempty :=
  (w.balanced h.1 h.2).live (embed p.A T i j)

theorem bounded (h : p.Earlier i a) (T : Finset (Fin m)) (j : ↥(focus p.A T i)) :
    ((lists p T i a j).card:ℝ)⁻¹ ≤ invCap (p.b i.val) :=
  (w.balanced h.1 h.2).short (embed p.A T i j)

theorem coins (h : p.Earlier i a) (F : Finset (Fin n) → Prop) :
    (p.K i.val a).pr (fun x => F x.1) = (P i).pr F := by
  rw [w.kernel,policy_eq (w.ready h.1 h.2)]
  exact draw_coin (D:=p.A i) (L:=fun j => (p.board a i.val j).live i) (w.ready h.1 h.2) _ _

theorem allowed (h : p.Earlier i a) {x : Frame n m} (support : (p.K i.val a).w x ≠ 0) :
    (P i).w x.1 ≠ 0 := by
  rw [w.kernel,policy_eq (w.ready h.1 h.2)] at support
  exact (draw_support support).1

variable (s : Scale p q k δ) (short : T.card ≤ k)
include s short

theorem specified (h : p.Earlier i a) (f : ↥(focus p.A T i) → Fin n)
    (ok : feasible (lists p T i a) f) :
    |(p.K i.val a).pr (picks Subtype.val f) - nominal (lists p T i a)| ≤
      localError p.z (p.b i.val) (focus p.A T i).card * nominal (lists p T i a) := by
  let D := focus p.A T i
  let I := ↥D
  let C := liveRows (p.board a i.val) p.A i
  let B := 10/p.b i.val
  let η := Walk.gap switchCap p.z (p.b i.val)
  let G := Pass C (q i) (coinGap n (p.A i) (q i))
  have r : Ready C G B η p.l (Walk.switchDepth p.z) := w.ready h.1 h.2
  have base := w.balanced h.1 h.2
  have card : Fintype.card I ≤ k := by
    rw [Fintype.card_coe]; exact (card_le_card (subset_selected ..)).trans short
  have le : (Fintype.card I:ℝ) ≤ k := Nat.cast_le.mpr card
  have gap := (w.room i).slack
  have narrow := (mul_le_mul_of_nonneg_right le gap.le).trans (s.gap i)
  have pos := (w.current i).rank
  have cost : 0 ≤ Walk.edgeError switchCap p.z (p.b i.val) := by
    unfold Walk.edgeError Walk.gap switchCap
    positivity
  have cheap := (mul_le_mul_of_nonneg_right le cost).trans (s.edge i)
  have size (x : ↥(p.A i)) : (Fintype.card I:ℝ)^2 ≤ (C x).card := by
    have e : (C x).card = degree p.A i.val x.val := (w.valid h.1 x.val).size i
    rw [e]
    exact (pow_le_pow_left₀ (by positivity) le 2).trans
      ((s.square i).trans (w.ranks i x.val).1)
  have bd := r.choice_error (w.marks i) (by linarith [base.low]) base.up base.live
    size base.short (s.common i _ card)
    (fun _ pass => base.small_errors pass (embed p.A T i) narrow)
    (w.failed h.1 h.2) (card.trans s.size) cheap (embed_inj p.A T i) ok.1 ok.2
  rw [w.kernel,policy_eq (w.ready h.1 h.2)]
  have eq := draw_picks (D:=p.A i) (L:=fun j => (p.board a i.val j).live i)
    (w.ready h.1 h.2) (P i) (embed p.A T i) f
  rw [show picks Subtype.val f =
    picks (fun u => (embed p.A T i u).val) f from rfl,eq]
  simp only [Fintype.card_coe,localError,invCap,Walk.edgeError,B,η,I,D] at bd ⊢
  exact bd

theorem relative (h : go p T i.val a b) (x : Frame n m) :
    |Replay.ratio (p.K i.val b) (refKernel p P T i.val a)
      (π p.A T i.val a b) (tests p.A T i.val a b) x - 1| ≤ δ i.val := by
  obtain ⟨valid,same⟩ := aligned h
  rw [ref_at,same,π,tests,range_at]
  by_cases empty : focus p.A T i = ∅
  · rw [exceptional_close empty (coins w valid),sub_self,abs_zero]
    exact s.nonneg _ i.isLt
  have num := (card_le_card (subset_selected p.A T i)).trans short
  refine ordinary_close empty (live w valid T) (cap_nn w i) (bounded w valid T)
    (s.collisions w short i) (err_nn w i (focus p.A T i).card) ?_
    (specified w s short valid) x
  simpa [Law.collisionCost] using s.cost i _ num

theorem close : Replay.Close (refKernel p P T) (factor p P T) δ := by
  apply Replay.close_steps s.nonneg
  intro t ht a b h x
  exact relative w s short (i:=⟨t,ht⟩) h x

end RotaPacking.Main.Local
