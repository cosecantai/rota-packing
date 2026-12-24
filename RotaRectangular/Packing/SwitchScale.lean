module

public import RotaRectangular.Packing.Matching
public import RotaRectangular.Packing.Tails

/-! Explicit constants for a switch of length ceil(32 z). The positive
scale b is at most exp z, as are the dimensions in the packing process. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

def switchDepth (z : ℝ) := ⌈32 * z⌉₊ - 2

def gap (c z b : ℝ) := (1 + 640 * (c + 34)) * z^2 / b

def edgeError (c z b : ℝ) := 4 * gap c z b + 3 * (10 / b)

variable {b z J c : ℝ} {l : ℕ}

theorem depth_bounds (hz : 1 ≤ z) :
    0 < ⌈10*z⌉₊ ∧ 2 * ⌈10*z⌉₊ ≤ switchDepth z + 1 ∧
    ((switchDepth z + 1 : ℕ) : ℝ) ≤ 32*z := by
  have s := Nat.le_ceil (10*z)
  have t := Nat.le_ceil (32*z)
  have su := Nat.ceil_lt_add_one (show 0 ≤ 10*z by positivity)
  have tu := Nat.ceil_lt_add_one (show 0 ≤ 32*z by positivity)
  have p : 0 < ⌈10*z⌉₊ := by exact_mod_cast (show (0 : ℝ) < ⌈10*z⌉₊ by linarith)
  have more : 2 * ⌈10*z⌉₊ + 2 ≤ ⌈32*z⌉₊ := by
    exact_mod_cast (show 2 * (⌈10*z⌉₊ : ℝ) + 2 ≤ ⌈32*z⌉₊ by linarith)
  have eq : switchDepth z + 1 + 1 = ⌈32*z⌉₊ := by unfold switchDepth; omega
  refine ⟨p,by omega,?_⟩
  rw [← eq,Nat.cast_add,Nat.cast_one] at tu
  linarith

theorem power_error (hz : 1 ≤ z) (hb : 0 < b) (upper : b ≤ Real.exp z)
    (stat : Real.exp (-z) ≤ J) :
    (1/2 : ℝ)^⌈10*z⌉₊ ≤ z^2 / b * J := by
  have half : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [exp_half_le])
  have h := pow_le_pow_left₀ (by norm_num) half ⌈10*z⌉₊
  rw [← Real.exp_nat_mul] at h
  have j : Real.exp (-z) ≤ z^2 / b := by
    rw [Real.exp_neg,← one_div]
    exact (one_div_le_one_div_of_le hb upper).trans
      (div_le_div_of_nonneg_right (by nlinarith) hb.le)
  refine h.trans (le_trans ?_ (mul_le_mul j stat (Real.exp_pos _).le (by positivity)))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [Nat.le_ceil (10*z)]

theorem loss_error (hz : 1 ≤ z) (hb : 0 < b) (_hc : 0 ≤ c)
    (stat : 0 ≤ J) (hl : (l : ℝ) ≤ c * z) :
    loss (10/b) J l (switchDepth z + 1) ≤ 640 * (c+34) * z^2 / b * J := by
  let k := switchDepth z + 1
  have small : (k : ℝ) ≤ 32*z := (depth_bounds hz).2.2
  have big : (l : ℝ) + 2 + k ≤ (c+34)*z := by linarith
  calc
    _ = (k : ℝ) * ((l : ℝ) + 2 + k) * ((10/b)*(2*J)) := by unfold loss k; ring
    _ ≤ 32*z * ((c+34)*z) * ((10/b)*(2*J)) := by gcongr
    _ = _ := by ring

theorem standard_band (hz : 1 ≤ z) (hb : 0 < b) (hc : 0 ≤ c)
    (upper : b ≤ Real.exp z) (stat : Real.exp (-z) ≤ J)
    (hl : (l : ℝ) ≤ c * z) (small : gap c z b ≤ 1/2) :
    Band (10/b) J (gap c z b) l (switchDepth z) := by
  have h := depth_bounds hz
  refine ⟨by unfold gap; positivity,small,⌈10*z⌉₊,h.1,h.2.1,?_⟩
  refine (add_le_add (power_error hz hb upper stat)
    (loss_error hz hb hc ((Real.exp_pos _).le.trans stat) hl)).trans_eq ?_
  unfold gap
  ring

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ}

omit [DecidableEq E] [DecidableEq Y] in
theorem Regular.gap_band (r : Regular P (10/b) J)
    (hz : 1 ≤ z) (hb : 0 < b) (hc : 0 ≤ c)
    (upper : b ≤ Real.exp z) (card : (Fintype.card E : ℝ) ≤ Real.exp z)
    (hl : (l : ℝ) ≤ c * z) (small : gap c z b ≤ 1/2) :
    Band (10/b) J (gap c z b) l (switchDepth z) := by
  refine standard_band hz hb hc upper ?_ hl small
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith [r.stationary,mul_le_mul_of_nonneg_right card r.mass.le]

/-- Section 2, one-edge error at most an explicit constant times z²/b
times the product of the matrix entry and the conditioning probability. -/
theorem marginal_bound (r : Regular P (10/b) J)
    (hz : 1 ≤ z) (hb : 0 < b) (hc : 0 ≤ c)
    (upper : b ≤ Real.exp z) (card : (Fintype.card E : ℝ) ≤ Real.exp z)
    (small : gap c z b ≤ 1/2)
    {F : Finset E} {τ : E → Y} {x : E} {y : Y}
    (frozen : (F.card : ℝ) ≤ c * z) (free : x ∉ F) (outside : ∀ i ∈ F, τ i ≠ y) :
    |(matching r.toStochastic).pr (present F τ x y) -
      P x y * (matching r.toStochastic).pr (Frozen F τ)| ≤
      edgeError c z b * (P x y * (matching r.toStochastic).pr (Frozen F τ)) :=
  edge_error r (r.gap_band hz hb hc upper card frozen small) le_rfl free outside

end RotaPacking.Walk
