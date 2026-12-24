module

public import RotaRectangular.Packing.GuardFamily

/-! Explicit numerical budgets for Section 10, written with an arbitrary
logarithmic scale z ≥ 1 satisfying n ≤ exp z. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

structure Counts (n i u R : ℕ) (z : ℝ) : Prop where
  nlarge : 2 ≤ n
  zlarge : 1 ≤ z
  size : (n : ℝ) ≤ Real.exp z
  rows : i ≤ n
  tokens : u ≤ n ^ 2
  holes : R ≤ n

namespace Counts

variable {n i u R b k : ℕ} {z μ a : ℝ} (h : Counts n i u R z)

include h

theorem code (pos : 1 ≤ b) :
    (codeBound i u b : ℝ) ≤ Real.exp (9 * z * b) := by
  have two : 2 ≤ (n : ℝ) := by exact_mod_cast h.nlarge
  have rows : (i : ℝ) ≤ n := Nat.cast_le.mpr h.rows
  have tok : (u : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast h.tokens
  have left : (i : ℝ) + 1 ≤ Real.exp (2*z) := by
    rw [two_mul,Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (Nat.cast_nonneg _) h.size)
    nlinarith
  have right : (u : ℝ) + 1 ≤ Real.exp (3*z) := by
    rw [show 3*z = z+z+z by ring,Real.exp_add,Real.exp_add]
    refine le_trans ?_ (mul_le_mul (mul_self_le_mul_self (Nat.cast_nonneg _) h.size)
      h.size (Nat.cast_nonneg _) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right two (sq_nonneg (n : ℝ))]
  have x := pow_le_pow_left₀ (by positivity) left b
  have y := pow_le_pow_left₀ (by positivity) right b
  unfold codeBound
  push_cast
  refine (mul_le_mul (rows.trans h.size)
    (mul_le_mul x (mul_self_le_mul_self (by positivity) y)
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp]
  have one : (1 : ℝ) ≤ b := by exact_mod_cast pos
  nlinarith [h.zlarge]

theorem flats (large : 4400 * z ≤ μ) : flatTail i u R μ ≤ Real.exp (-99 * z) := by
  unfold flatTail
  have each (b : ℕ) (hb : b ∈ Icc 1 R) :
      (codeBound i u b : ℝ) * Real.exp (-(μ * b) / 40) ≤ Real.exp (-100*z) := by
    have pos := (mem_Icc.mp hb).1
    refine (mul_le_mul_of_nonneg_right (h.code pos) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have one : (1 : ℝ) ≤ b := by exact_mod_cast pos
    nlinarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) b),h.zlarge]
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h.holes).trans h.size)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem single (large : 100 * z ≤ a) : i * Real.exp (-a) ≤ Real.exp (-99 * z) := by
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h.rows).trans h.size)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem subsets (large : 100 * z ≤ a) :
    (1 + Real.exp (-a)) ^ i - 1 ≤ 2 * Real.exp (-99 * z) := by
  have le : 1 + Real.exp (-a) ≤ Real.exp (Real.exp (-a)) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have bound := pow_le_pow_left₀ (by positivity) le i
  rw [← Real.exp_nat_mul] at bound
  have small := h.single large
  have nn : 0 ≤ i * Real.exp (-a) := by positivity
  have lt : |i * Real.exp (-a)| ≤ 1 := by
    rw [abs_of_nonneg nn]
    exact small.trans (Real.exp_le_one_iff.mpr (by linarith [h.zlarge]))
  have e := Real.abs_exp_sub_one_le lt
  rw [abs_of_nonneg nn] at e
  linarith [(le_abs_self _).trans e]

theorem all_early (large : 10000000 * z ≤ μ) :
    earlyCost i u R μ ≤ Real.exp (-98 * z) * 6 := by
  have pos := h.zlarge
  have a := h.single (a := μ / 8) (by linarith)
  have b := h.flats (μ := μ) (by linarith)
  have c := h.subsets (a := μ / 20) (by linarith)
  have d := h.subsets (a := μ / 100000) (by linarith)
  have le : Real.exp (-99*z) ≤ Real.exp (-98*z) := Real.exp_le_exp.mpr (by linarith)
  unfold earlyCost markCost
  rw [show -μ / 8 = -(μ/8) by ring]
  linarith

theorem guards (large : 10000000 * z ≤ μ) (money : 20000 * z ≤ k) :
    guardCost i u R k μ (1/100) ≤ 2 * Real.exp (-99 * z) := by
  have pos := h.zlarge
  have a := h.single (a := (1/100) * k / 2) (by linarith)
  have b := h.flats (μ := 2 * (1/100) * μ) (by linarith)
  unfold guardCost
  rw [show -((1/100) * (k : ℝ)) / 2 = -((1/100) * k / 2) by ring]
  linarith

end Counts
theorem total_guard_cost {J : Type*} [Fintype J] {n k : ℕ} {z μ : ℝ}
    (i u R : J → ℕ) (size : (Fintype.card J : ℝ) ≤ Real.exp z) (pos : 1 ≤ z)
    (h : ∀ j, Counts n (i j) (u j) (R j) z)
    (large : 10000000 * z ≤ μ) (money : 20000 * z ≤ k) :
    (∑ j, guardCost (i j) (u j) (R j) k μ (1/100)) < 1 := by
  refine lt_of_le_of_lt (sum_le_sum (fun j _ => (h j).guards large money)) ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right size (by positivity)) ?_
  rw [mul_left_comm,← Real.exp_add]
  have le : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_lt_one_iff]
  linarith

end RotaPacking
