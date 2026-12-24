module

public import RotaRectangular.Packing.Switch

/-! Finite weighted matching estimates. Odds inequalities are stated
after clearing denominators, so no division by a zero partition
function or a zero edge weight is needed. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {x : E} {y : Y} {τ : E → Y} {F : Finset E}
  {f : (E ≃ Y) → ℝ} {d : ℕ} {a b L U : ℝ}

def part (P : Matrix E Y ℝ) (f : (E ≃ Y) → ℝ) (A : (E ≃ Y) → Prop) :=
  ∑ M, matchingWeight P M * bit (A M) * f M

theorem part_nn (nn : ∀ i j, 0 ≤ P i j) (pos : ∀ M, 0 ≤ f M)
    (A : (E ≃ Y) → Prop) : 0 ≤ part P f A :=
  sum_nonneg (fun M _ => mul_nonneg (mul_nonneg (weight_nn nn M) (bit_nn _)) (pos _))

def flow (P : Matrix E Y ℝ) (F : Finset E) (τ : E → Y) (x : E) (y : Y)
    (d : ℕ) (f : (E ≃ Y) → ℝ) :=
  ∑ M, ∑ p : Fin (d+1) → E, link P x M p * bit (Outward F τ x y M p) * f M

def reverseFlow (P : Matrix E Y ℝ) (F : Finset E) (τ : E → Y) (x : E) (y : Y)
    (d : ℕ) (f : (E ≃ Y) → ℝ) :=
  ∑ M, ∑ p : Fin (d+1) → E, link P x M p * bit (Inward F τ x y M p) * f M

theorem flow_eq (P : Matrix E Y ℝ) (F : Finset E) (τ : E → Y) (x : E) (y : Y)
    (d : ℕ) (f : (E ≃ Y) → ℝ) :
    flow P F τ x y d f = ∑ M, (matchingWeight P M * bit (present F τ x y M) * f M) *
      simpleCost (directed P M) F (d+1) x x := by
  apply sum_congr rfl
  intro M _
  rw [← sum_mul,outward_total]
  ring

theorem reverse_eq (P : Matrix E Y ℝ) (τ : E → Y) (x : E) (y : Y)
    (d : ℕ) (f : (E ≃ Y) → ℝ) (free : ∀ i ∈ F, τ i ≠ y) :
    reverseFlow P F τ x y d f = (∑ M, (matchingWeight P M * bit (absent F τ x y M) * f M) *
      simpleCost (directed P M) F d (M.symm y) x) * P x y := by
  rw [sum_mul]
  apply sum_congr rfl
  intro M _
  rw [← sum_mul,inward_total _ _ _ _ free]
  ring

/-- A switch can change the additional multiplier by bounded factors. -/
def Tilt (F : Finset E) (τ : E → Y) (x : E) (y : Y) (d : ℕ)
    (f : (E ≃ Y) → ℝ) (a b : ℝ) :=
  ∀ (M : E ≃ Y) (p : Fin (d+1) → E), Inward F τ x y M p →
    a * f M ≤ f (switch x p M) ∧ f (switch x p M) ≤ b * f M

theorem flow_tilt (nn : ∀ i j, 0 ≤ P i j) (free : x ∉ F) (tilt : Tilt F τ x y d f a b) :
    a * reverseFlow P F τ x y d f ≤ flow P F τ x y d f ∧
      flow P F τ x y d f ≤ b * reverseFlow P F τ x y d f := by
  have le (M : E ≃ Y) (p : Fin (d+1) → E) :
      a * (link P x M p * bit (Inward F τ x y M p) * f M) ≤
        link P x M p * bit (Inward F τ x y M p) * f (switch x p M) ∧
      link P x M p * bit (Inward F τ x y M p) * f (switch x p M) ≤
        b * (link P x M p * bit (Inward F τ x y M p) * f M) := by
    by_cases ok : Inward F τ x y M p
    · rw [bit_yes ok,mul_one,mul_left_comm a,mul_left_comm b]
      exact ⟨mul_le_mul_of_nonneg_left (tilt M p ok).1 (link_nn nn _ _ _),
        mul_le_mul_of_nonneg_left (tilt M p ok).2 (link_nn nn _ _ _)⟩
    · simp [bit_no ok]
  rw [flow,switched_sum P τ y free]
  unfold reverseFlow
  simp only [mul_sum]
  exact ⟨sum_le_sum (fun M _ => sum_le_sum (fun p _ => (le M p).1)),
    sum_le_sum (fun M _ => sum_le_sum (fun p _ => (le M p).2))⟩

theorem weighted_path (nn : ∀ i j, 0 ≤ P i j) (pos : ∀ M, 0 ≤ f M)
    (A : (E ≃ Y) → Prop) (g : (E ≃ Y) → ℝ) (bounds : ∀ M, L ≤ g M ∧ g M ≤ U) :
    part P f A * L ≤ ∑ M, matchingWeight P M * bit (A M) * f M * g M ∧
    (∑ M, matchingWeight P M * bit (A M) * f M * g M) ≤ part P f A * U := by
  have wt (M : E ≃ Y) : 0 ≤ matchingWeight P M * bit (A M) * f M :=
    mul_nonneg (mul_nonneg (weight_nn nn M) (bit_nn _)) (pos _)
  simp only [part,sum_mul]
  exact ⟨sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (bounds M).1 (wt M),
    sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (bounds M).2 (wt M)⟩

theorem odds (nn : ∀ i j, 0 ≤ P i j) (pos : ∀ M, 0 ≤ f M)
    (free : x ∉ F) (outside : ∀ i ∈ F, τ i ≠ y) (na : 0 ≤ a) (nb : 0 ≤ b)
    (tilt : Tilt F τ x y d f a b)
    (out : ∀ M, L ≤ simpleCost (directed P M) F (d+1) x x ∧
      simpleCost (directed P M) F (d+1) x x ≤ U)
    (ins : ∀ M, L ≤ simpleCost (directed P M) F d (M.symm y) x ∧
      simpleCost (directed P M) F d (M.symm y) x ≤ U) :
    a * (part P f (absent F τ x y) * L * P x y) ≤ part P f (present F τ x y) * U ∧
    part P f (present F τ x y) * L ≤ b * (part P f (absent F τ x y) * U * P x y) := by
  have compare := flow_tilt nn free tilt
  rw [flow_eq,reverse_eq _ _ _ _ _ _ outside] at compare
  have fwd := weighted_path nn pos (present F τ x y) _ out
  have rev := weighted_path nn pos (absent F τ x y) _ ins
  exact ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rev.1 (nn _ _)) na).trans
      (compare.1.trans fwd.2),
    fwd.1.trans (compare.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right rev.2 (nn _ _)) nb))⟩

end RotaPacking.Walk
