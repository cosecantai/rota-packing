module

public import RotaRectangular.Packing.LabelProfile
public import RotaRectangular.Packing.PairProfile
public import RotaRectangular.Packing.SparseProfile

/-! Discharge the complete finite checklist and extract the specified
width of disjoint transversals. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late RotaRectangular

namespace RotaPacking.Design

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s)

theorem hall_cost (o : Fin n) : hallCost w.A s.r s.k o ≤ rare s.z := by
  have h := w.card_holes o
  have np := s.np
  have sp := w.sp o
  have rp := s.rp
  have le : slack w.A o*s.r ≤ n :=
    (mul_le_of_le_one_left rp.le (slack_le w.A o)).trans s.rank_le
  unfold hallCost
  calc
    _ ≤ (n:ℝ)*(((n:ℝ)+n)*n+1)*Real.exp (-(10*(s.k:ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul h
        (add_le_add_left (mul_le_mul (add_le_add_left h _) le (by positivity) (by positivity)) _)
        (by positivity) np.le
    _ ≤ (n:ℝ)^4 * Real.exp (-(10*(s.k:ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have y : 3*(n:ℝ)^3 ≤ (n:ℝ)^4 := by
        linarith [mul_le_mul_of_nonneg_right s.n_large (pow_nonneg np.le 3),pow_nonneg np.le 3]
      linarith [le_self_pow₀ (show 1 ≤ (n:ℝ) by linarith [s.n_large]) (show 3 ≠ 0 by decide)]
    _ ≤ _ := by
      rw [s.nz,← Real.exp_nat_mul,← Real.exp_add,rare,Real.exp_le_exp]
      push_cast
      linarith [s.k_low,s.big]

theorem estimates {ρ : Ranks n s.m} (laws : ∀ j, RowRank n n (ρ j)) :
    Estimates (w.run ρ) w.params where
  main := w.calibrated laws
  heights := w.heights
  rank := s.rank_big
  localScale := w.localScale ρ
  cost := w.cost ρ
  many := s.many
  size := s.kl
  cells := w.cell ρ
  cap := s.β_pos.le
  budget := w.budget
  nonneg := s.B_pos.le
  marks := s.up.le
  prob := fun _ hi => s.q_early hi
  funds := s.funds
  columns := w.columnScale
  frequency := fun _ hi => w.frequency ρ hi
  pairLimit := s.pair_pos
  skip := fun _ hi => s.early_skip hi
  restriction := fun _ hi => w.restricted ρ hi
  hallScale := fun _ hi => w.hallScale hi
  leftSize := fun i _ => w.left_size i
  rightSize := fun i _ => mul_pos (w.pos i) s.rp
  labelLimit := fun i _ => w.enough i
  enough := fun i _ => (w.label_eq i).le
  shared := w.shared
  common := fun o _ i _ hi => w.common o i hi
  sparse := s.sparse
  left := s.left
  right := s.right
  hall := fun i _ => w.hall_cost i

end Scene

theorem Size.packed {n : ℕ} (s : Size n) : RankPacking n (width (a*F) n) := by
  obtain ⟨w⟩ := s.choose
  intro ρ rows
  exact (w.estimates (ρ:=ρ) rows).packed

end RotaPacking.Design
