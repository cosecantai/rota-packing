module

public import RotaRectangular.Packing.Process

/-! A scalar exponential bound for finite histories. This form allows
a nonpositive conditional mean for the one-sided inequality. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular.TraceBound

namespace RotaPacking.Law

variable {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] (P : Law Ω)

theorem scalar_step (S : Finset Ω) (d : Ω → ℝ) (v θ : ℝ)
    (pos : 0 ≤ θ) (bound : ∀ a ∈ S, |θ * d a| ≤ 1)
    (center : P.localMean S d ≤ 0)
    (variance : P.localMean S (fun a => d a ^ 2) ≤ v * P.weight S) :
    P.localMean S (fun a => Real.exp (θ * d a)) ≤
      Real.exp (θ ^ 2 * v) * P.weight S := by
  have le (a : Ω) (ha : a ∈ S) :
      Real.exp (θ * d a) ≤ 1 + θ * d a + θ ^ 2 * d a ^ 2 := by
    have eq := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (bound a ha))
    rw [mul_pow] at eq
    linarith
  refine (P.local_mono le).trans ?_
  rw [P.local_add,P.local_add,P.local_const,P.local_scale,P.local_scale]
  linarith [mul_le_mul_of_nonneg_left center pos,
    mul_le_mul_of_nonneg_left variance (sq_nonneg θ),
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (θ^2*v)) (P.weight_nn S)]

theorem scalar_exp (H : ℕ → Ω → κ) (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ) (T : ℕ) (θ : ℝ)
    (pos : 0 ≤ θ) (start : ∀ a, Y 0 a = 0)
    (past : ∀ t < T, ∀ a b, H t a = H t b → Y t a = Y t b)
    (bound : ∀ t < T, ∀ a, |θ * (Y (t+1) a - Y t a)| ≤ 1)
    (center : ∀ t < T, ∀ a, P.localMean (fiber (H t) a)
      (fun b => Y (t+1) b - Y t b) ≤ 0)
    (variance : ∀ t < T, ∀ a, P.localMean (fiber (H t) a)
      (fun b => (Y (t+1) b - Y t b)^2) ≤ v t * P.weight (fiber (H t) a)) :
    P.mean (fun a => Real.exp (θ * Y T a)) ≤ Real.exp (θ^2 * ∑ t ∈ range T, v t) := by
  rw [mul_sum]
  refine P.exponential H (fun t a => θ * Y t a) (fun t => θ^2 * v t) T
    (fun a => by rw [start,mul_zero]) (fun t ht a b eq => by rw [past t ht a b eq]) ?_
  intro t ht a
  simp only [← mul_sub]
  exact P.scalar_step _ _ _ θ pos (fun b _ => bound t ht b) (center t ht a) (variance t ht a)

theorem scalar_tail (H : ℕ → Ω → κ) (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ) (T : ℕ) (θ : ℝ)
    (pos : 0 ≤ θ) (start : ∀ a, Y 0 a = 0)
    (past : ∀ t < T, ∀ a b, H t a = H t b → Y t a = Y t b)
    (bound : ∀ t < T, ∀ a, |θ * (Y (t+1) a - Y t a)| ≤ 1)
    (center : ∀ t < T, ∀ a, P.localMean (fiber (H t) a)
      (fun b => Y (t+1) b - Y t b) ≤ 0)
    (variance : ∀ t < T, ∀ a, P.localMean (fiber (H t) a)
      (fun b => (Y (t+1) b - Y t b)^2) ≤ v t * P.weight (fiber (H t) a)) (s : ℝ) :
    P.pr (fun a => s ≤ Y T a) ≤ Real.exp (θ^2 * (∑ t ∈ range T, v t) - θ * s) := by
  have exp := P.scalar_exp H Y v T θ pos start past bound center variance
  refine le_trans (P.exp_markov (f := fun a => θ * Y T a) (a := θ * s)
    (fun _ h => mul_le_mul_of_nonneg_left h pos)) ?_
  rw [sub_eq_add_neg,Real.exp_add]
  exact mul_le_mul_of_nonneg_right exp (Real.exp_pos _).le

end RotaPacking.Law
