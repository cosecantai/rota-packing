module

public import RotaRectangular.Packing.TokenLoads

/-! Unrestricted P7 from the matrix bound and the simultaneous P5
load bootstrap. The state keeps updating all rows, hence this bound
holds through the terminal time even on rows already played. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound RotaPacking.Walk

namespace RotaPacking.Main

variable {n m T : ℕ} {z c B : ℝ}

theorem matrix_error (hz : 10 ≤ z) (nc : 0 ≤ c) (bp : 0 < B) (large : z^3 ≤ B) :
    error z c B 2 (Real.sqrt (2+cutOrder z)) ≤ tolerance c * Real.sqrt (z/B) := by
  have nz : 0 ≤ z := by linarith
  have w : 0 ≤ z/B := by positivity
  have order : 2 + (cutOrder z:ℝ) ≤ 400*z := by
    unfold cutOrder
    push_cast
    linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ 200*z by positivity)]
  have low : z*z ≤ B := by
    refine le_trans ?_ large
    nlinarith [mul_nonneg (show 0 ≤ z-1 by linarith) (sq_nonneg z)]
  have scale : z*(z/B) ≤ 1 := by rw [← mul_div_assoc]; exact (div_le_one bp).mpr low
  have step : Real.sqrt (2+cutOrder z) * (z/B) ≤ 20 * Real.sqrt (z/B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt w]
    linarith [mul_le_mul_of_nonneg_right order (sq_nonneg (z/B)),
      mul_le_mul_of_nonneg_right scale w]
  have add : Real.sqrt (2*(z/B)) ≤ 2 * Real.sqrt (z/B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt w]
    linarith
  have h := coefficient_large nc
  have le : coefficient c * 22 ≤ tolerance c := by unfold tolerance; nlinarith
  refine (error_bound nz nc bp (by norm_num) le_rfl large (Real.sqrt_nonneg _)).trans ?_
  have small := add_le_add add step
  linarith [mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ coefficient c),
    mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg (z/B))]

theorem value_row (S : Board n m) (o : Fin n) (j : Fin m) :
    ∑ y, value S o j y ≤ 1 := by
  classical
  have eq : ∑ y, bit (y ∈ (S j).live o) = (((S j).live o).card:ℝ) := by
    rw [bit_sum,univ_inter]
  simp only [value,weights,of_apply,← sum_mul,eq]
  exact mul_inv_le_one

namespace Run

variable {p : Run n m} {a : Log n m} {o : Fin n}

def operator (p : Run n m) (B : ℝ) (T : ℕ) (o : Fin n) (a : Log n m) :=
  controls (value (p.board a T) o - flat (Fin m) (Fin n) (n:ℝ)⁻¹)
    ((tolerance p.c * Real.sqrt (p.z/B))^2)

theorem full_amount (p : Run n m) (o y : Fin n) (a : Log n m) (t : ℕ) :
    ∑ j, value (p.board a t) o j y = p.amount univ o y a t :=
  (sum_attach univ (fun j => value (p.board a t) o j y)).symm

theorem operator_of_good (w : p.RegularTime T B) (h : p.history T a)
    (cap : ∀ y, p.stable B T univ o y a)
    (good : ¬ p.viewFail 0 T o id (fun _ => id) B 2 (cutOrder p.z) a) :
    p.operator B T o a := by
  have view : p.viewGood 0 T o id (fun _ => id) 2 a := by
    refine ⟨h,fun i hi _ => ⟨fun j => (value_row _ _ j).trans (by norm_num),fun y => ?_⟩⟩
    change (∑ j, value (p.board a i.val) o j y) ≤ 2
    rw [p.full_amount]
    exact (amount_le (cap y _ hi.le (p.restrict h hi.le))).trans (guard_small w univ)
  have yes := of_not_not (fun no => good ⟨view,no⟩)
  have init : p.view o id (fun _ => id) a 0 = flat (Fin m) (Fin n) (n:ℝ)⁻¹ := by
    ext j y
    simp [Run.view,flat]
  rw [init] at yes
  have lim := matrix_error w.log w.coefficient w.rank w.large
  have nn : 0 ≤ error p.z p.c B 2 (Real.sqrt (2+cutOrder p.z)) := by
    have := w.pos
    have := w.rank
    have := w.coefficient
    unfold error Seq.radius stepSize
    positivity
  exact Norm.grow yes (pow_le_pow_left₀ nn lim 2)

theorem operator_tail (w : p.RegularTime T B) (o : Fin n) :
    p.P.pr (fun a => p.history T a ∧ ¬ p.operator B T o a) ≤
      n * ((T+1:ℝ)*failure p.z) + failure p.z := by
  have sz := (Nat.cast_le.mpr w.width).trans w.order
  have vd := view_tail w.toWindow (Nat.zero_le T) (by norm_num) (u:=2) le_rfl
    (Cutoff.ordinary w.log le_rfl) sz o (Function.injective_id (α:=Fin m)) (fixed 0 id)
    (fun _ => Function.injective_id (α:=Fin n))
  let E (y : Fin n) (a) := ¬ p.stable B T univ o y a
  have rows : p.P.pr (fun a => ∃ y, E y a) ≤ n*((T+1:ℝ)*failure p.z) := by
    refine ((p.P.union_bound univ E (fun _ h =>
      by obtain ⟨y,hy⟩ := h; exact ⟨y,mem_univ _,hy⟩)).trans
      (sum_le_sum (fun y _ => stable_tail w univ o y))).trans_eq (by simp)
  refine le_trans (p.P.union_two ?_) (add_le_add rows vd)
  rintro a ⟨h,bad⟩
  by_contra! no
  exact bad (operator_of_good w h (fun y => of_not_not (no.1 y)) no.2)

end Run
end RotaPacking.Main
