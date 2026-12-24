module

public import RotaRectangular.Packing.Reciprocal
public import RotaRectangular.Packing.Kernel

/-! Averaging reciprocal products after test failures are assigned zero
weight. The estimate retains the signed first moment of each error. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

theorem Law.abs_mean (P : Law Ω) (f : Ω → ℝ) :
    |P.mean f| ≤ P.mean (fun a => |f a|) := by
  refine (abs_sum_le_sum_abs ..).trans_eq ?_
  exact sum_congr rfl (fun a _ => by rw [abs_mul,abs_of_nonneg (P.nn a)])

theorem Law.mean_error (P : Law Ω) {f g F : Ω → ℝ}
    (h : ∀ a, P.w a ≠ 0 → |f a - g a| ≤ F a) :
    |P.mean f - P.mean g| ≤ P.mean F := by
  rw [← P.mean_sub]
  exact (P.abs_mean _).trans (P.mean_le h)

namespace Reciprocal

variable {u : Ω → I → ℝ} {m v δ ε : ℝ} {Q : Law Ω} {G : Ω → Prop}

def tested (G : Ω → Prop) (u : Ω → I → ℝ) (a : Ω) := bit (G a) * product (u a)

def meanCost (k : ℕ) (m v δ : ℝ) :=
  k * m + (2 + 4 * (k:ℝ)) * (k * v) + (1 + k) * δ

omit [Fintype Ω] in
theorem tested_nn (small : ∀ a, G a → ∑ i, |u a i| ≤ 1/2) (a : Ω) :
    0 ≤ tested G u a := by
  by_cases h : G a
  · rw [tested,bit_yes h,one_mul]
    have half (i : I) : |u a i| ≤ 1/2 :=
      (single_le_sum (f:=fun j => |u a j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans (small a h)
    refine le_trans ?_ (lower half)
    linarith [le_abs_self (∑ i, u a i),abs_sum_le_sum_abs (u a) univ,small a h]
  · simp [tested,h]

omit [Fintype Ω] in
theorem tested_error (small : ∀ a, G a → ∑ i, |u a i| ≤ 1/2)
    (bound : ∀ a i, |u a i| ≤ 1) (a : Ω) :
    |tested G u a - (1 - ∑ i, u a i)| ≤
      remainder (u a) + (1 + (Fintype.card I:ℝ)) * bit (¬ G a) := by
  by_cases h : G a
  · simpa [tested,h] using expansion (small a h)
  · rw [tested,bit_no h,zero_mul,zero_sub,abs_neg,bit_yes h,mul_one]
    have nn : 0 ≤ remainder (u a) := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    have up : (∑ i, |u a i|) ≤ (Fintype.card I:ℝ) := by
      simpa using sum_le_sum (s:=univ) (fun i _ => bound a i)
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith [abs_sum_le_sum_abs (u a) univ]

theorem average (small : ∀ a, G a → ∑ i, |u a i| ≤ 1/2)
    (bound : ∀ a i, |u a i| ≤ 1) (bad : Q.pr (fun a => ¬ G a) ≤ δ)
    (first : ∀ i, |Q.mean (fun a => u a i)| ≤ m)
    (second : ∀ i, Q.mean (fun a => (u a i)^2) ≤ v) :
    |Q.mean (tested G u) - 1| ≤ meanCost (Fintype.card I) m v δ := by
  have dev := Q.mean_error (fun a _ => tested_error small bound a)
  rw [Q.mean_sub,Q.mean_const,Q.mean_sum univ (fun i a => u a i),Q.mean_add,
    Q.mean_scale (1 + (Fintype.card I:ℝ))] at dev
  have total : |∑ i, Q.mean (fun a => u a i)| ≤ Fintype.card I * m := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    simpa using sum_le_sum (s:=univ) (fun i _ => first i)
  have rem : Q.mean (fun a => remainder (u a)) ≤
      (2 + 4 * (Fintype.card I:ℝ)) * (Fintype.card I * v) := by
    unfold remainder
    rw [Q.mean_scale,Q.mean_sum univ (fun i a => (u a i)^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using sum_le_sum (s:=univ) (fun i _ => second i)
  have fail := mul_le_mul_of_nonneg_left bad (by positivity : 0 ≤ 1 + (Fintype.card I:ℝ))
  unfold Law.pr at fail
  unfold meanCost
  rw [abs_le] at dev total ⊢
  constructor <;> linarith [dev.1,dev.2,total.1,total.2]

theorem weighted_average {x : Ω → ℝ} {b : ℝ}
    (close : |Q.mean (tested G u) - 1| ≤ δ)
    (bn : 0 ≤ b) (en : 0 ≤ ε)
    (h : ∀ a, Q.w a ≠ 0 →
      |x a - b * tested G u a| ≤ ε * (b * tested G u a)) :
    |Q.mean x - b| ≤ (δ + ε * (1 + δ)) * b := by
  have dev := Q.mean_error h
  rw [Q.mean_scale,Q.mean_scale,Q.mean_scale] at dev
  have bound := abs_le.mp close
  have hi : b * Q.mean (tested G u) ≤ b * (1+δ) :=
    mul_le_mul_of_nonneg_left (by linarith [bound.2]) bn
  have lo : b * (1-δ) ≤ b * Q.mean (tested G u) :=
    mul_le_mul_of_nonneg_left (by linarith [bound.1]) bn
  have mult := mul_le_mul_of_nonneg_left hi en
  rw [abs_le] at dev ⊢
  constructor <;> linarith [dev.1,dev.2]

end Reciprocal
end RotaPacking
