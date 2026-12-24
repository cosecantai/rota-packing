module

public import RotaRectangular.Packing.Law
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Weighted walks for the matching switch. A walk with d internal
vertices has d+1 edges. Internal vertices are encoded as a function
on Fin d so all path sums are ordinary finite sums. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E : Type*} {d : ℕ}

def word (W : Matrix E E ℝ) (x y : E) : List E → ℝ
  | [] => W x y
  | z :: p => W x z * word W z y p

def cost (W : Matrix E E ℝ) (x y : E) (p : Fin d → E) := word W x y (List.ofFn p)

def Simple (F : Finset E) (x y : E) (p : Fin d → E) :=
  Function.Injective p ∧ ∀ i, p i ∉ F ∧ p i ≠ x ∧ p i ≠ y

theorem cost_cons (W : Matrix E E ℝ) (x y z : E) (p : Fin d → E) :
    cost W x y (Fin.cons z p) = W x z * cost W z y p := by
  rw [cost,List.ofFn_cons,word]
  rfl

theorem word_nn {W : Matrix E E ℝ} (nn : ∀ i j, 0 ≤ W i j) (x y : E) (p : List E) :
    0 ≤ word W x y p := by
  induction p generalizing x with
  | nil => exact nn _ _
  | cons z p ih => exact mul_nonneg (nn _ _) (ih z)

theorem cost_nn {W : Matrix E E ℝ} (nn : ∀ i j, 0 ≤ W i j)
    (x y : E) (p : Fin d → E) : 0 ≤ cost W x y p := word_nn nn x y _

variable [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem sum_cons (f : (Fin (d+1) → E) → ℝ) :
    ∑ p, f p = ∑ z, ∑ p : Fin d → E, f (Fin.cons z p) := by
  let e := @Fin.consEquiv d (fun _ => E)
  rw [← e.sum_comp f,Fintype.sum_prod_type]
  rfl

def simpleCost (W : Matrix E E ℝ) (F : Finset E) (d : ℕ) (x y : E) :=
  ∑ p : Fin d → E, cost W x y p * bit (Simple F x y p)

theorem total (W : Matrix E E ℝ) (d : ℕ) (x y : E) :
    ∑ p : Fin d → E, cost W x y p = (W ^ (d+1)) x y := by
  induction d generalizing x with
  | zero =>
    simp [cost,word]
  | succ d ih =>
    rw [sum_cons,pow_succ',Matrix.mul_apply]
    exact sum_congr rfl (fun z _ => by simp_rw [cost_cons,← mul_sum,ih])

theorem power_nn {W : Matrix E E ℝ} (nn : ∀ i j, 0 ≤ W i j)
    (k : ℕ) (x y : E) : 0 ≤ (W ^ k) x y := by
  cases k with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split <;> norm_num
  | succ d =>
    rw [← total]
    exact sum_nonneg fun p _ => cost_nn nn _ _ p

/-- Weight of walks visiting a fixed forbidden vertex at time i+1. -/
theorem visit (W : Matrix E E ℝ) (x y a : E) (i : Fin d) :
    ∑ p : Fin d → E, cost W x y p * bit (p i = a) =
      (W ^ (i.val+1)) x a * (W ^ (d-i.val)) a y := by
  induction d generalizing x with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      rw [sum_cons,sum_eq_single_of_mem a (mem_univ _)]
      · simp only [Fin.cons_zero,bit_yes True.intro,mul_one,cost_cons,Fin.val_zero,Nat.sub_zero,
          Nat.zero_add,pow_one,← mul_sum,total]
      · intro z _ hz
        simp [hz]
    | succ i =>
      rw [sum_cons,Fin.val_succ,Nat.succ_sub_succ_eq_sub,pow_succ' W (i.val+1),
        Matrix.mul_apply,sum_mul]
      apply sum_congr rfl
      intro z _
      simp only [Fin.cons_succ,cost_cons,mul_assoc,← mul_sum]
      rw [ih z i]

/-- A return from i to the same vertex at j factors through the
diagonal of the shorter power. No independence is used. -/
theorem collision {W : Matrix E E ℝ} (nn : ∀ i j, 0 ≤ W i j) (x y : E)
    (i j : Fin d) (lt : i < j) {c : ℝ}
    (diag : ∀ z, (W ^ (j.val - i.val)) z z ≤ c) :
    ∑ p : Fin d → E, cost W x y p * bit (p j = p i) ≤
      c * (W ^ (d+1-(j.val-i.val))) x y := by
  induction d generalizing x with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ lt).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_succ,Fin.val_zero,Nat.sub_zero,Nat.succ_sub_succ_eq_sub] at diag ⊢
        have eq : d + 1 - j.val = d - j.val + 1 := by omega
        rw [sum_cons,eq,pow_succ',Matrix.mul_apply,mul_sum]
        apply sum_le_sum
        intro z _
        simp only [Fin.cons_succ,Fin.cons_zero,cost_cons,mul_assoc,← mul_sum]
        rw [visit]
        calc
          _ ≤ W x z * (c * (W ^ (d - j.val)) z y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (diag z)
              (power_nn nn _ _ _)) (nn _ _)
          _ = _ := mul_left_comm _ _ _
      | succ i =>
        have ilt : i < j := Fin.succ_lt_succ_iff.mp lt
        simp only [Fin.val_succ,Nat.succ_sub_succ_eq_sub] at diag ⊢
        have eq : d + 1 + 1 - (j.val - i.val) = d + 1 - (j.val - i.val) + 1 := by omega
        rw [sum_cons,eq,pow_succ',Matrix.mul_apply,mul_sum]
        apply sum_le_sum
        intro z _
        simp only [Fin.cons_succ,cost_cons,mul_assoc,← mul_sum]
        exact (mul_le_mul_of_nonneg_left (ih z i j ilt diag) (nn _ _)).trans_eq
          (mul_left_comm _ _ _)

end RotaPacking.Walk
