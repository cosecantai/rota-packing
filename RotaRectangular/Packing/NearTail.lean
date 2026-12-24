module

public import RotaRectangular.Packing.Near

/-! Per-row probability for the normalized late graph estimates. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Main

variable {n m : ℕ} {p : Run n m} {i : Fin n}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))}

namespace Calibrated

variable (w : Calibrated p q P)
include w

theorem matrix_tail (s : Restricted p q i) : p.P.pr (p.matrixBad i) ≤ failure p.z := by
  have t := w.horizon n le_rfl
  have nn : 0 ≤ 2*slack p.A i := by linarith [s.initial.slack]
  have su : 2*slack p.A i ≤ 2 := by linarith [slack_le p.A i]
  exact Run.view_tail t.toWindow i.isLt nn su (Cutoff.small t.log s.sparse)
    ((Nat.cast_le.mpr t.width).trans t.order) i (f:=holeCol p.A i)
    Subtype.val_injective (index_frozen p.A i) (index_inj p.A i)

theorem near_tail (s : Restricted p q i) :
    p.P.pr (fun a => p.Success a ∧ ¬ p.Near i a) ≤ Real.exp (-37*p.z) := by
  have t := w.horizon n le_rfl
  let L (j : Fin m) (a) := p.Success a ∧ ¬ p.shareGood i j a
  let R (y : Fin n) (a) := ¬ p.stable (p.b n) n (holesAt p.A i) i y a
  let left (a) := ∃ j ∈ holesAt p.A i, L j a
  let right (a) := ∃ y, R y a
  have small : ((holesAt p.A i).card:ℝ) ≤ n := by
    exact_mod_cast ((card_le_univ (holesAt p.A i)).trans
      (show Fintype.card (Fin m) ≤ n by simpa using t.width))
  have nn : 0 ≤ failure p.z := (Real.exp_pos _).le
  have le : p.P.pr left ≤ n * (failure p.z + (n+1:ℝ)*failure p.z) := by
    refine ((p.P.union_bound (holesAt p.A i) L (fun _ h => h)).trans
      (sum_le_sum (fun j hj => w.share_tail s (mem_compl.mp hj)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right small (by positivity)
  have ri : p.P.pr right ≤ n*((n+1:ℝ)*failure p.z) := by
    refine ((p.P.union_bound univ R (fun _ h =>
      by obtain ⟨y,hy⟩ := h; exact ⟨y,mem_univ _,hy⟩)).trans
      (sum_le_sum (fun y _ => Run.stable_tail t (holesAt p.A i) i y))).trans_eq (by simp)
  have aux := (p.P.union_two (A:=fun a => right a ∨ p.matrixBad i a)
    (fun _ h => h)).trans (add_le_add ri (w.matrix_tail s))
  refine ((p.P.union_two ?_).trans (add_le_add le aux)).trans ?_
  · rintro a ⟨ha,bad⟩
    by_contra! no
    apply bad
    refine Run.near t s ha ?_ ?_ no.2.2
    · intro j hj
      exact by_contra fun e => no.1 ⟨j,hj,ha,e⟩
    · exact fun y => by_contra fun e => no.2.1 ⟨y,e⟩
  · have n1 := Real.one_le_exp_iff.mpr t.pos.le
    have e : (n:ℝ)^2 ≤ Real.exp (2*p.z) := by
      rw [two_mul,Real.exp_add,← sq]
      exact pow_le_pow_left₀ (by positivity) t.order _
    have f : Real.exp p.z ≤ Real.exp (2*p.z) := Real.exp_le_exp.mpr (by linarith [t.log])
    have scalar : 2*(n:ℝ)^2 + 3*n + 1 ≤ Real.exp (3*p.z) := by
      rw [show 3*p.z = p.z + 2*p.z by ring,Real.exp_add]
      have g : 6 ≤ Real.exp p.z := by linarith [Real.add_one_le_exp p.z,t.log]
      linarith [mul_le_mul_of_nonneg_right g (Real.exp_pos (2*p.z)).le,t.order]
    have high := mul_le_mul_of_nonneg_right scalar nn
    have eq : Real.exp (3*p.z)*failure p.z = Real.exp (-37*p.z) := by
      rw [failure,← Real.exp_add]; congr 1; ring
    rw [eq] at high
    linarith

end Calibrated
end RotaPacking.Main
