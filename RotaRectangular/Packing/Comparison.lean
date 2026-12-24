module

public import RotaRectangular.Packing.Scalar

/-! Section 7, finite change of law. We bound the product of the
likelihoods by the exponential of their centered sum. This keeps the
cost quadratic in the one-step errors. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular.TraceBound

namespace RotaPacking

variable {Ω κ : Type*} [Fintype Ω] [DecidableEq κ]
  {Q P : Law Ω} {H : ℕ → Ω → κ} {r : ℕ → Ω → ℝ} {δ : ℕ → ℝ} {T : ℕ} {θ : ℝ}

def deviation (r : ℕ → Ω → ℝ) (t : ℕ) (a : Ω) :=
  ∑ s ∈ range t, (r s a - 1)

def density (r : ℕ → Ω → ℝ) (t : ℕ) (a : Ω) :=
  ∏ s ∈ range t, r s a

/-- The current likelihood is predictable up to the previous step.
The mean bound permits failed tests, whose mass need not be reassigned. -/
structure Likelihood (Q : Law Ω) (H : ℕ → Ω → κ)
    (r : ℕ → Ω → ℝ) (δ : ℕ → ℝ) (T : ℕ) : Prop where
  past : ∀ t < T, ∀ a b, H t a = H t b → ∀ s < t, r s a = r s b
  nonneg : ∀ t < T, ∀ a, 0 ≤ r t a
  mean : ∀ t < T, ∀ a,
    Q.localMean (fiber (H t) a) (r t) ≤ Q.weight (fiber (H t) a)
  close : ∀ t < T, ∀ a, |r t a - 1| ≤ δ t

namespace Likelihood

variable (h : Likelihood Q H r δ T)
include h

theorem product_le (a : Ω) : density r T a ≤ Real.exp (deviation r T a) := by
  unfold density deviation
  rw [Real.exp_sum]
  apply prod_le_prod₀
  · exact fun s hs => h.nonneg s (mem_range.mp hs) a
  · intro s _
    simpa using Real.add_one_le_exp (r s a - 1)

theorem mgf (pos : 0 ≤ θ) (small : ∀ t < T, θ * δ t ≤ 1) :
    Q.mean (fun a => Real.exp (θ * deviation r T a)) ≤
      Real.exp (θ^2 * ∑ t ∈ range T, (δ t)^2) := by
  have step (t : ℕ) (a : Ω) : deviation r (t+1) a - deviation r t a = r t a - 1 := by
    rw [deviation,deviation,sum_range_succ,add_sub_cancel_left]
  refine Q.scalar_exp H (deviation r) (fun t => (δ t)^2) T θ pos
    (fun _ => by simp [deviation]) ?_ ?_ ?_ ?_
  · intro t ht a b eq
    exact sum_congr rfl (fun s hs => by rw [h.past t ht a b eq s (mem_range.mp hs)])
  · intro t ht a
    rw [step,abs_mul,abs_of_nonneg pos]
    exact (mul_le_mul_of_nonneg_left (h.close t ht a) pos).trans (small t ht)
  · intro t ht a
    simp_rw [step]
    have m := h.mean t ht a
    unfold Law.localMean Law.weight at *
    simp only [mul_sub,mul_one,sum_sub_distrib]
    exact sub_nonpos.mpr m
  · intro t ht a
    rw [← Q.local_const]
    apply Q.local_mono
    intro b _
    rw [step,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.close t ht b) _

omit h in
theorem exp_three_fifths : Real.exp (3/5) ≤ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := 3/5) (by norm_num)
  linarith [(le_abs_self _).trans h]

theorem split (big : 1 ≤ θ) (A : Ω → Prop) (a : Ω) :
    density r T a * bit (A a) ≤ 2 * bit (A a) +
      Real.exp ((1 - θ) * (3/5)) * Real.exp (θ * deviation r T a) := by
  by_cases ha : A a
  · rw [bit_yes ha,mul_one,mul_one]
    by_cases lo : deviation r T a ≤ 3/5
    · exact ((h.product_le a).trans ((Real.exp_le_exp.mpr lo).trans exp_three_fifths)).trans
        (le_add_of_nonneg_right (by positivity))
    · refine (h.product_le a).trans (le_add_of_nonneg_of_le (by norm_num) ?_)
      rw [← Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr (le_of_not_ge lo))]
  · rw [bit_no ha,mul_zero,mul_zero,zero_add]
    positivity

/-- The success event may include postprocessing and extra independent
draws in both laws. The density identity is required only on that event. -/
theorem compare (big : 12 ≤ θ) (small : ∀ t < T, θ * δ t ≤ 1)
    (budget : θ^2 * (∑ t ∈ range T, (δ t)^2) ≤ θ / 20)
    (A : Ω → Prop) (ratio : ∀ a, A a → P.w a ≤ Q.w a * density r T a) :
    P.pr A ≤ 2 * Q.pr A + Real.exp (-θ / 2) := by
  have start : P.pr A ≤ Q.mean (fun a => density r T a * bit (A a)) := by
    apply sum_le_sum
    intro a _
    by_cases ha : A a
    · simpa [bit_yes ha] using ratio a ha
    · simp [bit_no ha]
  refine (start.trans (Q.mean_mono (h.split (by linarith : 1 ≤ θ) A))).trans ?_
  rw [Q.mean_add,Q.mean_scale,Q.mean_scale]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (h.mgf (by linarith) small) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end Likelihood
end RotaPacking
