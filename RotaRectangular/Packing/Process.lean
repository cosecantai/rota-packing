module

public import RotaRectangular.Packing.Law
public import RotaRectangular.MatrixProcess

/-! Finite exponential estimates over successive histories. A conditional
bound is written without division, so histories of zero weight are harmless. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular.TraceBound

namespace RotaPacking.Law

variable {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] (P : Law Ω)

def weight (S : Finset Ω) := ∑ a ∈ S, P.w a

def localMean (S : Finset Ω) (f : Ω → ℝ) := ∑ a ∈ S, P.w a * f a

def localPr (S : Finset Ω) (A : Ω → Prop) := P.localMean S (fun a => bit (A a))

theorem weight_nn (S : Finset Ω) : 0 ≤ P.weight S := sum_nonneg (fun _ _ => P.nn _)

theorem local_mono {S : Finset Ω} {f g : Ω → ℝ} (h : ∀ a ∈ S, f a ≤ g a) :
    P.localMean S f ≤ P.localMean S g :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (P.nn a)

theorem local_scale (S : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    P.localMean S (fun a => c * f a) = c * P.localMean S f := by
  unfold localMean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem local_add (S : Finset Ω) (f g : Ω → ℝ) :
    P.localMean S (fun a => f a + g a) = P.localMean S f + P.localMean S g := by
  simp [localMean,mul_add,sum_add_distrib]

theorem local_const (S : Finset Ω) (c : ℝ) :
    P.localMean S (fun _ => c) = c * P.weight S := by
  simp [localMean,weight,← sum_mul,mul_comm c]

theorem local_sum (S : Finset Ω) {I : Type*} (T : Finset I) (f : I → Ω → ℝ) :
    P.localMean S (fun a => ∑ i ∈ T, f i a) = ∑ i ∈ T, P.localMean S (f i) := by
  simp only [localMean,mul_sum]
  rw [sum_comm]

theorem local_union (S : Finset Ω) {I : Type*} (T : Finset I)
    (f : I → Ω → Prop) {A : Ω → Prop} (cover : ∀ a ∈ S, A a → ∃ i ∈ T, f i a) :
    P.localPr S A ≤ ∑ i ∈ T, P.localPr S (f i) := by
  unfold localPr
  rw [← P.local_sum S T (fun i a => bit (f i a))]
  refine P.local_mono (fun a ha => ?_)
  by_cases h : A a
  · obtain ⟨i,hi,hf⟩ := cover a ha h
    rw [bit_yes h,← bit_yes hf]
    exact single_le_sum (fun i _ => bit_nn (f i a)) hi
  · rw [bit_no h]
    exact sum_nonneg fun _ _ => bit_nn _

/-- Iterate a conditional exponential moment bound. -/
theorem exponential (history : ℕ → Ω → κ) (Z : ℕ → Ω → ℝ) (v : ℕ → ℝ) (T : ℕ)
    (start : ∀ a, Z 0 a = 0)
    (past : ∀ t < T, ∀ a b, history t a = history t b → Z t a = Z t b)
    (step : ∀ t < T, ∀ a, P.localMean (fiber (history t) a)
      (fun b => Real.exp (Z (t+1) b - Z t b)) ≤
        Real.exp (v t) * P.weight (fiber (history t) a)) :
    P.mean (fun a => Real.exp (Z T a)) ≤ Real.exp (∑ t ∈ range T, v t) := by
  have step' (t : ℕ) (ht : t < T) (a : Ω) :
      ∑ b ∈ fiber (history t) a, P.w b * Real.exp (Z (t+1) b) ≤
        Real.exp (v t) * ∑ b ∈ fiber (history t) a, P.w b * Real.exp (Z t b) := by
    let S := fiber (history t) a
    have before : ∑ b ∈ S, P.w b * Real.exp (Z t b) =
        P.weight S * Real.exp (Z t a) := by
      rw [weight,sum_mul]
      exact sum_congr rfl fun b hb => by rw [past t ht b a (mem_filter.mp hb).2]
    rw [before,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (step t ht a) (Real.exp_pos _).le)
    unfold localMean
    rw [sum_mul]
    apply sum_le_sum
    intro b hb
    rw [mul_assoc,← Real.exp_add,← past t ht b a (mem_filter.mp hb).2,sub_add_cancel]
  have le := iterate_bound history P.w (fun t a => Real.exp (Z t a)) v T step'
  simpa [mean,start,P.total] using le

/-- An increment of at most one on a conditional event and at most
zero elsewhere costs at most twice the conditional event probability. -/
theorem unit_cost (S : Finset Ω) (z : Ω → ℝ) (A : Ω → Prop) (p : ℝ)
    (bound : ∀ a ∈ S, z a ≤ bit (A a)) (rate : P.localPr S A ≤ p * P.weight S) :
    P.localMean S (fun a => Real.exp (z a)) ≤ Real.exp (2 * p) * P.weight S := by
  have le (a : Ω) (ha : a ∈ S) : Real.exp (z a) ≤ 1 + 2 * bit (A a) := by
    refine (Real.exp_le_exp.mpr (bound a ha)).trans ?_
    have nn := bit_nn (A a)
    have top : |bit (A a)| ≤ 1 := by unfold bit; split <;> norm_num
    have h := Real.abs_exp_sub_one_le top
    rw [abs_of_nonneg nn] at h
    linarith [(le_abs_self _).trans h]
  refine (P.local_mono le).trans ?_
  rw [P.local_add,P.local_const,P.local_scale]
  unfold localPr at rate
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*p)) (P.weight_nn S)]

end RotaPacking.Law
