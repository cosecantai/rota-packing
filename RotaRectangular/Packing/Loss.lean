module

public import RotaRectangular.Packing.Sequential

/-! Initial exponential estimates for the sequential allocation.
A frequency bound for tokens and a bound on intersections between two
columns suffice for all the individual witness accounts. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {J E C : Type*} [Fintype J] [DecidableEq J] [DecidableEq E] [Fintype E]
  [Fintype C] {I : J → Type*} [(j : J) → Fintype (I j)]
  {ρ : J → Finset E → ℕ} {A : (j : J) → I j → Finset E}
  {k : ℕ} {t : ℝ} {g : C → Guard J E}

def frequency (D : J → Finset E) (e : E) := (univ.filter fun j => e ∈ D j).card

omit [Fintype E] [DecidableEq J] in
theorem total_hits (D : J → Finset E) (W : Finset E) :
    ∑ j, hits W (D j) = ∑ e ∈ W, (frequency D e : ℝ) := by
  have eq (j : J) : hits W (D j) = ∑ e ∈ W, indicator (D j) e :=
    (mass_indicator (D j) W).symm
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl (fun e _ => ?_)
  simp [frequency,indicator]

omit [Fintype E] [DecidableEq J] in
theorem guard_estimate (G : Guard J E) (D : J → Finset E)
    (hk : 0 < k) (pos : 0 < t) {d : ℕ} (freq : ∀ e, frequency D e ≤ d)
    (small : 4 * (d : ℝ) * G.watch.card ≤ k * G.limit) :
    Real.exp (t * (-G.limit) + ∑ j, G.charge D k t j) ≤
      Real.exp (-(t * G.limit) / 2) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have all : (∑ j, hits G.watch (D j)) ≤ (d : ℝ) * G.watch.card := by
    rw [total_hits]
    refine (sum_le_sum (fun e (_ : e ∈ G.watch) => (Nat.cast_le (α := ℝ)).mpr
      (freq e))).trans_eq ?_
    simp [mul_comm]
  have eq : (∑ j, G.charge D k t j) = 2 * (t * ((∑ j, hits G.watch (D j)) / k)) := by
    simp only [Guard.charge,div_eq_mul_inv,mul_sum,sum_mul]
  rw [eq, Real.exp_le_exp]
  have quarter : (∑ j, hits G.watch (D j)) / k ≤ G.limit / 4 := by
    rw [div_le_iff₀ kp]
    linarith
  linarith [mul_le_mul_of_nonneg_left quarter pos.le]

/-- The finite conditions matching the exponential loss estimates (P21). -/
theorem sequential_of_frequency (p : Protected ρ A g k t)
    {d : ℕ} (freq : ∀ e, frequency (allTokens A) e ≤ d)
    (small : ∀ c, 4 * (d : ℝ) * (g c).watch.card ≤ k * (g c).limit)
    (sum : (∑ c, Real.exp (-(t * (g c).limit) / 2)) < 1) :
    ∃ Q : J → Finset E, (∀ j, Rep (ρ j) (A j) (Q j)) ∧
      ∀ j l, j ≠ l → Disjoint (Q j) (Q l) :=
  sequential p ((sum_le_sum (fun c _ => guard_estimate (g c) _ p.copies p.pos freq
    (small c))).trans_lt sum)

end RotaPacking
