module

public import RotaRectangular.Packing.LateEvents

/-! Finite packing reduction. It suffices to build a pattern and
parameters satisfying the explicit numerical inequalities. No random
success event or allocation is part of those hypotheses. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaRectangular

namespace RotaPacking.Late

variable {n m : ℕ} {p : Run n m} {s : Parameters n m}

theorem full_price {z : ℝ} (big : 10 ≤ z)
    (order : (n:ℝ) ≤ Real.exp z) (width : (m:ℝ) ≤ Real.exp z) :
    earlyPrice m z + n*rowPrice n m z < 1 := by
  let x := Real.exp z
  let y := rare z
  have xp : 1 ≤ x := Real.one_le_exp_iff.mpr (by linarith)
  have yp : 0 < y := rare_pos z
  have cap : 10 * x^3 * y < 1 := by
    have cost : 10 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cost (by positivity)) yp.le) ?_
    unfold x y rare
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
    push_cast
    linarith
  refine lt_of_le_of_lt ?_ cap
  calc
    _ ≤ y+(y+(x*(x*y)+x*y))+x*(y+(y+(x*y+(x*(x*y+y)+y)))) := by
      unfold earlyPrice rowPrice
      change (n:ℝ) ≤ x at order
      change (m:ℝ) ≤ x at width
      gcongr
    _ = (2+4*x+3*x^2+x^3)*y := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ yp.le
      nlinarith [mul_le_mul_of_nonneg_right xp (sq_nonneg x)]

namespace Estimates

variable (w : Estimates p s)
include w

theorem good_plan : ∃ π : Plan n m, π.Good p.ρ := by
  obtain ⟨⟨a,z⟩,hit,early,late⟩ := (w.early_events.and w.late_events).choose
    (full_price w.large w.order w.width)
  have supported : ((stage p a).post s.d (usable p a)).w z ≠ 0 :=
    fun no => hit (mul_eq_zero_of_right _ no)
  exact plan w.main w.funds z supported early (fun i hi => late i hi early.main)

theorem packed : ∃ Q, Packed p.ρ Q := by
  obtain ⟨π,good⟩ := w.good_plan
  exact Plan.finish good (fun j => (w.main.rows j).toRankLaw)

end Estimates

theorem packing_of_estimates {a : ℝ} {N : ℕ} (ha : 1 ≤ a)
    (construct : ∀ n ≥ N, ∀ ρ : Ranks n (width a n), (∀ j, RowRank n n (ρ j)) →
      ∃ p : Run n (width a n), ∃ s, p.ρ = ρ ∧ Estimates p s) :
    PackingTarget := by
  apply packing_of_plans ha (N:=N)
  intro n hn ρ laws
  obtain ⟨p,s,h,good⟩ := construct n hn ρ laws
  rw [← h]
  exact good.good_plan

end RotaPacking.Late
