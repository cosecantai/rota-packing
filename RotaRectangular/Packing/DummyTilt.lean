module

public import RotaRectangular.Packing.Dummy

/-! Control of the mean number of dummy partners under exponential tilts. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d l : ℕ} {B J η ε t : ℝ}
  {f X : (E ≃ Y) → ℝ} {x : E} {y : Y} {F : Finset E} {τ : E → Y}

theorem tilt_edge (r : Regular P B J) (a : Band B J η l d) (e : 0 ≤ ε)
    (u : ε ≤ 1) (s : η ≤ ε/100) (b : B ≤ ε/100) (pos : ∀ M, 0 ≤ f M)
    (size : F.card ≤ l) (free : x ∉ F) (outside : ∀ i ∈ F, τ i ≠ y)
    (tilt : Tilt F τ x y d f (1-ε/50) (1+ε/50)) :
    |part P f (present F τ x y) - P x y * part P f (Frozen F τ)| ≤
      ε/2 * (P x y * part P f (Frozen F τ)) := by
  obtain ⟨lo,hi⟩ := edge_odds r a size free outside pos (by linarith) (by linarith) tilt
  have yes := part_nn r.nn pos (present F τ x y)
  have no := part_nn r.nn pos (absent F τ x y)
  have pn := r.nn x y
  have nn := a.nn
  have hd : 1 - 2 * (ε / 10) ≤ (1 - 2*η) * (1 - ε / 50) := by nlinarith
  have hu : (1 + 4*η) * (1 + ε / 50) ≤ 1 + 4 * (ε / 10) := by
    nlinarith [mul_le_of_le_one_right nn u]
  rw [split_part _ _ F τ x y]
  refine le_trans (relative yes no pn (r.entry x y) (show 0 ≤ ε/10 by positivity)
    (by linarith) ?_ ?_) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · linarith [mul_le_mul_of_nonneg_right hd (mul_nonneg pn no)]
  · linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg pn no)]

def expTilt (t : ℝ) (X : (E ≃ Y) → ℝ) := fun M => Real.exp (t * X M)

omit [Fintype E] [Fintype Y] [DecidableEq Y] in
theorem switch_tilt (u : ε ≤ 1) (tn : 0 ≤ t) (ts : t * (d + 2 : ℝ) ≤ ε/100)
    (lip : ∀ (M : E ≃ Y) (x : E) (p : Fin (d+1) → E),
      |X (switch x p M) - X M| ≤ (d : ℝ) + 2) :
    Tilt F τ x y d (expTilt t X) (1-ε/50) (1+ε/50) := by
  intro M p _
  let v := t * (X (switch x p M) - X M)
  have vb : |v| ≤ ε/100 := by
    unfold v
    rw [abs_mul,abs_of_nonneg tn]
    exact (mul_le_mul_of_nonneg_left (lip M x p) tn).trans ts
  have bd := abs_le.mp ((Real.abs_exp_sub_one_le (vb.trans (by linarith))).trans
    (show 2 * |v| ≤ ε / 50 by linarith))
  have eq : expTilt t X (switch x p M) = Real.exp v * expTilt t X M := by
    unfold expTilt
    rw [← Real.exp_add]
    congr 1
    unfold v
    ring
  rw [eq]
  have nn : 0 ≤ expTilt t X M := (Real.exp_pos _).le
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [bd.1]) nn,
    mul_le_mul_of_nonneg_right (by linarith [bd.2]) nn⟩

theorem tilt_count (r : Regular P B J) (a : Band B J η l d) (e : 0 ≤ ε)
    (u : ε ≤ 1) (s : η ≤ ε/100) (b : B ≤ ε/100)
    (tn : 0 ≤ t) (ts : t * (d + 2 : ℝ) ≤ ε/100)
    (lip : ∀ (M : E ≃ Y) (x : E) (p : Fin (d+1) → E),
      |X (switch x p M) - X M| ≤ (d : ℝ) + 2) (D : Finset E) (T : Finset Y) :
    |(∑ M, matchingWeight P M * expTilt t X M * count D T M) -
      target P D T * totalWeight P (expTilt t X)| ≤
      ε/2 * (target P D T * totalWeight P (expTilt t X)) := by
  rw [edge_numerators,target,sum_mul,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
  rw [← part_empty _ _ (fun _ => y)]
  exact tilt_edge r a e u s b (fun _ => (Real.exp_pos _).le)
    (by simp) (by simp) (by simp) (switch_tilt u tn ts lip)

end RotaPacking.Walk
