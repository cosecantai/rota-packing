module

public import RotaRectangular.Packing.Policy

/-! Inputs to the main-stage induction. They consist of numerical
bounds, the fixed incidence pattern, rank axioms and the specified row
kernel. No event of successful sampling is assumed. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular RotaPacking.Walk RotaPacking.Seq

namespace RotaPacking.Main

variable {n m : ℕ} {p : Run n m} {i : Fin n} {a : Log n m}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))}

structure Calibrated (p : Run n m) (q : Fin n → ℝ) (P : Fin n → Law (Finset (Fin n))) :
    Prop where
  rows : ∀ j, RowRank n n (p.ρ j)
  horizon : ∀ t ≤ n, p.RegularTime t (p.b t)
  room : ∀ i : Fin n, Room n m (p.b i.val) p.z p.c (coinGap n (p.A i) (q i)) p.l
  ranks : ∀ i : Fin n, ∀ j,
    p.b i.val/2 ≤ degree p.A i.val j ∧ (degree p.A i.val j:ℝ) ≤ 3*p.b i.val
  allow : ∀ i, 3/4 ≤ q i ∧ q i ≤ 1
  marks : ∀ i, Marks (P i) id (fun _ => q i) univ
  cost : ∀ t, p.ε t = accuracy p.z (p.b t)
  kernel : ∀ (i : Fin n) a, p.K i.val a =
    policy (p.board a i.val) p.A i (P i) (q i) (p.b i.val) p.z p.l

theorem make_calibrated {A : Pattern n m} {ρ : Ranks n m} {b : ℕ → ℝ}
    {z c : ℝ} {l : ℕ} (rows : ∀ j, RowRank n n (ρ j))
    (horizon : ∀ t ≤ n, Horizon n m t b (fun t => accuracy z (b t)) z c (b t) l)
    (room : ∀ i : Fin n, Room n m (b i.val) z c (coinGap n (A i) (q i)) l)
    (ranks : ∀ i : Fin n, ∀ j, b i.val/2 ≤ degree A i.val j ∧
      (degree A i.val j:ℝ) ≤ 3*b i.val)
    (allow : ∀ i, 3/4 ≤ q i ∧ q i ≤ 1)
    (marks : ∀ i, Marks (P i) id (fun _ => q i) univ) :
    Calibrated (make A ρ b q P z c l) q P := by
  refine ⟨rows,horizon,room,ranks,allow,marks,fun _ => rfl,?_⟩
  intro i a
  simp [make,Run.board]

namespace Calibrated

variable (w : Calibrated p q P)
include w

def residualGap (p : Run n m) (q : Fin n → ℝ) (i : Fin n) := coinGap n (p.A i) (q i)

theorem current (i : Fin n) : p.RegularTime i.val (p.b i.val) := w.horizon i.val i.isLt.le

theorem valid (good : Played p.ρ p.A a i.val) (j : Fin m) :
    Column.Valid (p.ρ j) (p.board a i.val j) (degree p.A i.val j) :=
  good.valid w.rows j

theorem balanced (good : Played p.ρ p.A a i.val) (ctrl : p.control i a) :
    Balanced (liveRows (p.board a i.val) p.A i) (q i) (residualGap p q i)
      (10/p.b i.val) (toleranceSq p.c p.z (p.b i.val)) :=
  Run.balanced (w.current i) (w.room i) (w.allow i).1 (w.allow i).2
    (w.valid good) (fun j => (w.ranks i j).1) ctrl

theorem ready (good : Played p.ρ p.A a i.val) (ctrl : p.control i a) :
    Rule (p.board a i.val) p.A i (q i) (p.b i.val) p.z p.l := by
  have t := w.current i
  have r := w.room i
  exact (w.balanced good ctrl).ready (by linarith [t.log]) t.rank
    (show 0 ≤ switchCap by unfold switchCap; norm_num) (r.limit.trans t.order)
    (by simpa using t.order) r.order r.error

theorem failed (good : Played p.ρ p.A a i.val) (ctrl : p.control i a) :
    (P i).pr (fun U => ¬ Pass (liveRows (p.board a i.val) p.A i)
      (q i) (residualGap p q i) U) ≤ exceptional p.z := by
  have t := w.current i
  have r := w.room i
  have order : p.b i.val/2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    linarith [r.limit,r.scale]
  have size (x : ↥(p.A i)) :
      p.b i.val/2 ≤ ((liveRows (p.board a i.val) p.A i x).card:ℝ) := by
    simp only [liveRows,(w.valid good _).size]
    exact (w.ranks i _).1
  refine ((w.balanced good ctrl).test_tail (w.marks i) order size).trans ?_
  have sz : (Fintype.card ↥(p.A i):ℝ) ≤ Real.exp p.z := by
    rw [Fintype.card_coe]
    have le := (card_le_univ (p.A i)).trans (by simpa using t.width : Fintype.card (Fin m) ≤ n)
    exact (Nat.cast_le.mpr le).trans t.order
  have fac : (Fintype.card ↥(p.A i):ℝ) + 1 ≤ 2*Real.exp p.z := by
    linarith [Real.one_le_exp_iff.mpr t.pos.le]
  have ex : 2 * (2:ℝ) ≤ Real.exp p.z := by linarith [Real.add_one_le_exp p.z,t.log]
  rw [← mul_assoc]
  have mul : ((Fintype.card ↥(p.A i):ℝ)+1)*2 ≤ Real.exp (p.z+p.z) := by
    rw [Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left ex (Real.exp_pos p.z).le]
  refine (mul_le_mul_of_nonneg_right mul (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,exceptional,Real.exp_le_exp]
  unfold residualGap
  linarith [r.coins,t.log]

theorem check (good : Played p.ρ p.A a i.val) (ctrl : p.control i a) :
    p.check i (Seq.take i.val a) := by
  unfold Run.check
  rw [w.kernel,p.board_take,policy_eq (w.ready good ctrl)]
  have t := w.current i
  refine ⟨w.valid good,w.ranks i,?_⟩
  rw [w.cost]
  have ok : 0 ≤ accuracy p.z (p.b i.val) := by
    have := t.rank
    unfold accuracy totalError coinError Reciprocal.meanCost exceptional edgeError gap switchCap
    positivity
  exact rate (A:=p.A) (i:=i) (L:=fun j => (p.board a i.val j).live i)
    (w.balanced good ctrl) (w.ready good ctrl) (w.marks i)
    (w.room i).scale (w.failed good ctrl) le_rfl ok

end Calibrated
end RotaPacking.Main
