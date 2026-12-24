module

public import RotaRectangular.Packing.PathWeights

/-! Iterating bounds on conditional means of nonnegative products. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular.TraceBound

namespace RotaPacking.Seq

variable {A : Type*} [Inhabited A] [DecidableEq A] [Fintype A] {n t : ℕ}

theorem average_step (K : Kernel n A) (ht : t < n) (f : Path n A → A → ℝ) :
    (law K).mean (fun a => f (take t a) (get a t)) ≤
      (law K).mean (fun a => (K t (take t a)).mean (f (take t a))) := by
  apply sum_le_of_fiber (take t)
  intro a
  have l : (∑ b ∈ fiber (take t) a, (law K).w b * f (take t b) (get b t)) =
      (law K).localMean (fiber (take t) a) (fun b => f (take t a) (get b t)) := by
    exact sum_congr rfl fun b hb => by dsimp; rw [(mem_filter.mp hb).2]
  have u : (∑ b ∈ fiber (take t) a, (law K).w b * (K t (take t b)).mean (f (take t b))) =
      (law K).weight (fiber (take t) a) * (K t (take t a)).mean (f (take t a)) := by
    rw [Law.weight,sum_mul]
    exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
  exact le_of_eq (l.trans ((local_mean K ht a (f (take t a))).trans u.symm))

def payoff (f : ℕ → Path n A → A → ℝ) (t : ℕ) (a : Path n A) :=
  ∏ i ∈ range t, f i (take i a) (get a i)

omit [DecidableEq A] [Fintype A] in
theorem payoff_past (f : ℕ → Path n A → A → ℝ) (t : ℕ) (a : Path n A) :
    payoff f t (take t a) = payoff f t a := by
  have eq : take t (take t a) = take t a := by
    apply take_iff.mpr
    intro i hi
    simp [get_take,hi]
  refine prod_congr rfl fun i hi => ?_
  rw [take_mono (mem_range.mp hi).le eq,take_iff.mp eq i (mem_range.mp hi)]

theorem payoff_bound (K : Kernel n A) (f : ℕ → Path n A → A → ℝ)
    (g : ℕ → ℝ) (nn : ∀ i a x, 0 ≤ f i a x) (ng : ∀ i < n, 0 ≤ g i)
    (step : ∀ i < n, ∀ a, (law K).w a ≠ 0 →
      (K i (take i a)).mean (f i (take i a)) ≤ g i) (ht : t ≤ n) :
    (law K).mean (payoff f t) ≤ ∏ i ∈ range t, g i := by
  induction t with
  | zero => simp [payoff,Law.mean,Law.total]
  | succ t ih =>
    let F (a : Path n A) (x : A) := payoff f t a * f t a x
    have eq : payoff f (t+1) = fun a => F (take t a) (get a t) := by
      funext a
      unfold F
      rw [payoff_past]
      exact prod_range_succ ..
    rw [eq,prod_range_succ]
    refine (average_step K ht F).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (ng t ht))
    rw [← Law.mean_mul]
    apply Law.mean_le
    intro a ha
    unfold F
    rw [Law.mean_scale,payoff_past]
    exact mul_le_mul_of_nonneg_left (step t ht a ha)
      (prod_nonneg fun i _ => nn _ _ _)

theorem product_bound (K : Kernel n A) (f : A → ℝ) (g : ℝ) (nn : ∀ x, 0 ≤ f x)
    (ng : 0 ≤ g) (step : ∀ i < n, ∀ a, (law K).w a ≠ 0 →
      (K i (take i a)).mean f ≤ g) :
    (law K).mean (fun a => ∏ i ∈ range n, f (get a i)) ≤ g ^ n := by
  change (law K).mean (payoff (fun _ _ => f) n) ≤ _
  simpa using payoff_bound K (fun _ _ => f) (fun _ => g) (fun _ _ => nn)
    (fun _ _ => ng) step (le_refl n)

end RotaPacking.Seq
