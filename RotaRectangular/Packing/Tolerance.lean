module

public import RotaRectangular.Packing.BlockTail

/-! Numerical closure of the endpoint estimates. The same fixed
constant is used for the token load bootstrap and the unrestricted
operator bound. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Main

variable {c z B u α J : ℝ}

def coefficient (c : ℝ) := 128*c + 8*Real.sqrt (3200*secondCost) + 6401
def tolerance (c : ℝ) := 4 * (coefficient c)^2
def deviation (c z B α : ℝ) :=
  tolerance c * (Real.sqrt (α * (z/B)) + z/B)
def guard (c z B α : ℝ) := α + deviation c z B α

theorem coefficient_large (nc : 0 ≤ c) : 128 ≤ coefficient c := by
  unfold coefficient
  linarith [Real.sqrt_nonneg (3200*secondCost)]

theorem tol_large (nc : 0 ≤ c) : 1 ≤ tolerance c := by
  unfold tolerance
  nlinarith [coefficient_large nc]

theorem deviation_nn (nz : 0 ≤ z) (bp : 0 < B) : 0 ≤ deviation c z B α := by
  unfold deviation tolerance
  positivity

theorem deviation_le (nz : 0 ≤ z) (bp : 0 < B) (a : α ≤ 1) :
    deviation c z B α ≤ deviation c z B 1 := by
  unfold deviation tolerance
  gcongr

theorem drift_bound (hz : 0 ≤ z) (bp : 0 < B) (nu : 0 ≤ u) (su : u ≤ 2)
    (large : z^3 ≤ B) : z^2/B*u ≤ 2*Real.sqrt (u*(z/B)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow 2,Real.sq_sqrt (by positivity)]
  field_simp
  have h : u*z^3 ≤ 4*B :=
    (mul_le_mul su large (by positivity) (by norm_num)).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg nu hz)]

theorem error_bound (hz : 0 ≤ z) (nc : 0 ≤ c) (bp : 0 < B) (nu : 0 ≤ u) (su : u ≤ 2)
    (large : z^3 ≤ B) (nj : 0 ≤ J) :
    error z c B u J ≤ coefficient c * (Real.sqrt (u*(z/B)) + J*(z/B)) := by
  let s := Real.sqrt (u*(z/B))
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have eq : variance B u * (50*z) = (3200*secondCost) * (u*(z/B)) := by
    unfold variance
    ring
  have pos := secondCost_pos
  unfold error Seq.radius stepSize
  rw [eq,Real.sqrt_mul (by positivity : 0 ≤ 3200*secondCost)]
  have low : 64/B*(c*z^2*u) ≤ 128*c*s := by
    unfold s
    rw [show 64/B*(c*z^2*u) = 64*c*(z^2/B*u) by ring]
    linarith [mul_le_mul_of_nonneg_left (drift_bound hz bp nu su large) nc]
  have b : 128*c+8*Real.sqrt (3200*secondCost) ≤ coefficient c := by
    unfold coefficient; linarith
  have d : 6400 ≤ coefficient c := by
    unfold coefficient; linarith [Real.sqrt_nonneg (3200*secondCost)]
  have h := mul_le_mul_of_nonneg_right b sn
  have h' := mul_le_mul_of_nonneg_right d (show 0 ≤ J*(z/B) by positivity)
  unfold s at *
  rw [show 16/B*J*(50*z) = 800*(J*(z/B)) by ring]
  linarith

theorem guard_bound (hz : 0 ≤ z) (nc : 0 ≤ c) (bp : 0 < B) (na : 0 ≤ α)
    (su : guard c z B α ≤ 2) (large : z^3 ≤ B) :
    error z c B (guard c z B α) 1 ≤ deviation c z B α := by
  let D := coefficient c
  let w := z/B
  let x := Real.sqrt (α*w)
  have nw : 0 ≤ w := by unfold w; positivity
  have nx : 0 ≤ x := Real.sqrt_nonneg _
  have nd : 128 ≤ D := coefficient_large nc
  have ng : 0 ≤ guard c z B α := add_nonneg na (deviation_nn hz bp)
  refine (error_bound hz nc bp ng su large (by norm_num : (0:ℝ) ≤ 1)).trans ?_
  have eq : guard c z B α = α + 4*D^2*(x+w) := rfl
  have hj : Real.sqrt (guard c z B α * w) ≤ x + 2*D*(x+w) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have ex : x^2 = α*w := Real.sq_sqrt (by positivity)
    rw [eq]
    have le : (x+w)*w ≤ (x+w)^2 := by nlinarith
    have b := mul_le_mul_of_nonneg_left le (sq_nonneg D)
    have t : 0 ≤ x*D*(x+w) := by positivity
    linarith
  change D * (Real.sqrt (guard c z B α * w) + 1*w) ≤ 4*D^2*(x+w)
  have high : D*(1+2*D) ≤ 4*D^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ D by linarith),
    mul_le_mul_of_nonneg_right high (add_nonneg nx nw)]

end RotaPacking.Main
