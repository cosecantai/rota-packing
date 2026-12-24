module

public import RotaRectangular.Packing.Load
public import RotaRectangular.Packing.TrackedTail

/-! Common deterministic budgets at one endpoint. The scalar and
matrix proofs use the same functional form, with a different jump
factor for the matrix. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Main

def cutOrder (z : ℝ) := ⌈200*z⌉₊ + 1200
def exceptional (z : ℝ) := Real.exp (-80*z)
def failure (z : ℝ) := Real.exp (-40*z)

structure Window (n T : ℕ) (b ε : ℕ → ℝ) (z c B : ℝ) (l : ℕ) : Prop where
  end_time : T ≤ n
  log : 10 ≤ z
  order : (n:ℝ) ≤ Real.exp z
  depth : cutOrder z ≤ l
  coefficient : 0 ≤ c
  rank : 0 < B
  lower : ∀ t < T, B ≤ b t
  decay : ∑ t ∈ range T, (4/b t)^2 ≤ 64/B
  tiny : ∀ t < T, loss (b t) (exceptional z) (ε t) (exceptional z) ≤ 1
  cost : ∀ t < T, loss (b t) (exceptional z) (ε t) (exceptional z) ≤ 4/b t * (c*z^2)

def secondCost := 7502 + Burden.constant 60

def meanStep (b : ℕ → ℝ) (z c u : ℝ) (t : ℕ) := (4/b t)^2 * (c*z^2*u)
def varStep (b : ℕ → ℝ) (u : ℝ) (t : ℕ) := (4/b t)^2 * (secondCost*u)
def variance (B u : ℝ) := 64/B * (secondCost*u)
def stepSize (B J : ℝ) := 16/B*J
def error (z c B u J : ℝ) :=
  64/B * (c*z^2*u) + Seq.radius (variance B u) (stepSize B J) (50*z)

theorem secondCost_pos : 0 < secondCost := by
  unfold secondCost
  linarith [Burden.constant_pos (by norm_num : (0:ℝ) ≤ 60)]

theorem variance_nn {B u : ℝ} (bp : 0 < B) (nu : 0 ≤ u) : 0 ≤ variance B u := by
  unfold variance; have := secondCost_pos; positivity

theorem stepSize_pos {B J : ℝ} (bp : 0 < B) (jp : 0 < J) : 0 < stepSize B J := by
  unfold stepSize; positivity

namespace Window

variable {n T l t : ℕ} {b ε : ℕ → ℝ} {z c B u : ℝ} (w : Window n T b ε z c B l)
include w

theorem pos : 0 < z := by linarith [w.log]

theorem scale (ht : t < T) : 0 < b t := w.rank.trans_le (w.lower t ht)

theorem first (nu : 0 ≤ u) (ht : t < T) :
    4/b t * loss (b t) (exceptional z) (ε t) (exceptional z) * u ≤
      meanStep b z c u t := by
  have p := w.scale ht
  unfold meanStep
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w.cost t ht)
    (by positivity : 0 ≤ 4/b t)) nu).trans_eq (by ring)

theorem mean_nn (nu : 0 ≤ u) : ∀ t < T, 0 ≤ meanStep b z c u t := by
  intro t _
  have := w.coefficient
  unfold meanStep
  positivity

omit w in
theorem var_nn (nu : 0 ≤ u) : ∀ t < T, 0 ≤ varStep b u t := by
  intro t _
  have := secondCost_pos
  unfold varStep
  positivity

theorem varSum (nu : 0 ≤ u) : ∑ t ∈ range T, varStep b u t ≤ variance B u := by
  have := secondCost_pos
  unfold varStep variance
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right w.decay (by positivity)

theorem threshold (nu : 0 ≤ u) (J : ℝ) :
    (∑ t ∈ range T, meanStep b z c u t) +
      Seq.radius (variance B u) (stepSize B J) (50*z) ≤ error z c B u J := by
  have := w.coefficient
  unfold meanStep error
  rw [← sum_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right w.decay (by positivity)) _

theorem total {p : ℝ} (hp : p ≤ 2*Real.exp z) :
    T * exceptional z + p * Real.exp (-(50*z)) ≤ failure z := by
  have ht := (Nat.cast_le (α:=ℝ)).mpr w.end_time
  have h := ht.trans w.order
  refine (add_le_add (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)).trans ?_
  unfold failure
  rw [mul_assoc,← Real.exp_add,← Real.exp_add]
  have one : Real.exp (z+-80*z) ≤ Real.exp (-49*z) := Real.exp_le_exp.mpr (by linarith [w.log])
  have two : z + -(50*z) = -49*z := by ring
  have three : 3 ≤ Real.exp (9*z) := by linarith [Real.add_one_le_exp (9*z),w.log]
  have e : 3 * Real.exp (-49*z) ≤ Real.exp (-40*z) :=
    (mul_le_mul_of_nonneg_right three (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  rw [two]
  linarith

end Window
end RotaPacking.Main
