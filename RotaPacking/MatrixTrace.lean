module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-!
# A finite trace exponential inequality for real matrices

The scalar estimate is summed in two orthonormal eigenbases. A quadratic
correction pays for replacing the exponential weights at the new matrix
by those at the old matrix. Only scalar exponentials are used.
-/

@[expose] public section
open Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace RotaRectangular.TraceBound
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A X B : Matrix n n ℝ}

/-- Evaluate a real function on an eigenbasis with exponential weights. -/
def weighted (hA : A.IsHermitian) (f : (n → ℝ) → ℝ) : ℝ :=
  ∑ i, Real.exp (hA.eigenvalues i) * f (hA.eigenvectorBasis i).ofLp

/-- The sum of the exponentials of all eigenvalues. -/
def potential (hA : A.IsHermitian) : ℝ :=
  ∑ i, Real.exp (hA.eigenvalues i)

lemma potential_nonneg (hA : A.IsHermitian) : 0 ≤ potential hA := by
  exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le

lemma exp_tangent (a b : ℝ) :
    Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by
  have h := Real.add_one_le_exp (a - b)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos b)] at h
  linarith

private lemma mixed_scalar (a b c d q : ℝ) (hd : d = (b - a) * c) :
    Real.exp b * (c^2 + 2*c*q - 3/2*d^2 - 2*q^2) ≤
    Real.exp a * (c^2 + c*d + 2*c*q + 3/2*d^2 + 2*q^2) := by
  have main : (Real.exp b - Real.exp a) * c^2 ≤ Real.exp b * (c*d) := by
    rw [hd]
    convert mul_le_mul_of_nonneg_right (exp_tangent a b) (sq_nonneg c) using 1
    ring
  have second (z : ℝ) (hz : d * z ≤ d^2/4 + z^2) :
      (Real.exp b - Real.exp a) * (c*z) ≤
        (Real.exp a + Real.exp b) * (d^2/4 + z^2) := by
    have hpos : 0 ≤ d^2/4 + z^2 := by positivity
    rcases le_total 0 (c*z) with h | h
    · calc
        _ ≤ (b - a) * Real.exp b * (c*z) :=
          mul_le_mul_of_nonneg_right (exp_tangent a b) h
        _ = Real.exp b * (d*z) := by rw [hd]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hz (Real.exp_pos b).le |>.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos a).le) hpos)
    · calc
        _ = (Real.exp a - Real.exp b) * (-(c*z)) := by ring
        _ ≤ (a - b) * Real.exp a * (-(c*z)) :=
          mul_le_mul_of_nonneg_right (exp_tangent b a) (neg_nonneg.mpr h)
        _ = Real.exp a * (d*z) := by rw [hd]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hz (Real.exp_pos a).le |>.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos b).le) hpos)
  have hq := second q (by nlinarith [sq_nonneg (d/2-q)])
  have hd' := second (d/2) (by nlinarith)
  linarith only [main, hq, hd']

omit [DecidableEq n] in
lemma flip (hX : X.IsHermitian) (u v : n → ℝ) :
    (X *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (X *ᵥ v) := by
  have ht : Xᵀ = X := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hX.eq]
  rw [dotProduct_mulVec, ← mulVec_transpose, ht]

lemma expand (hA : A.IsHermitian) (u v : n → ℝ) :
    ∑ i, (u ⬝ᵥ (hA.eigenvectorBasis i).ofLp) * (v ⬝ᵥ (hA.eigenvectorBasis i).ofLp) =
      u ⬝ᵥ v := by
  have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 u)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_comm v, mul_comm]

lemma expand_sq (hA : A.IsHermitian) (u : n → ℝ) :
    ∑ i, (u ⬝ᵥ (hA.eigenvectorBasis i).ofLp)^2 = u ⬝ᵥ u := by
  simpa only [pow_two] using expand hA u u

lemma unit (hA : A.IsHermitian) (i : n) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have h := real_inner_self_eq_norm_sq (hA.eigenvectorBasis i)
  rw [hA.eigenvectorBasis.orthonormal.1 i] at h
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, one_pow] using h

private lemma jump (hA : A.IsHermitian) (hB : B.IsHermitian)
    (he : B = A + X) (i j : n) :
    (X *ᵥ (hA.eigenvectorBasis i).ofLp) ⬝ᵥ (hB.eigenvectorBasis j).ofLp =
      (hB.eigenvalues j - hA.eigenvalues i) *
        ((hA.eigenvectorBasis i).ofLp ⬝ᵥ (hB.eigenvectorBasis j).ofLp) := by
  have h := flip hB (hA.eigenvectorBasis i).ofLp (hB.eigenvectorBasis j).ofLp
  rw [hB.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul] at h
  have he' : X = B - A := by rw [he, add_sub_cancel_left]
  rw [he', sub_mulVec, sub_dotProduct, h, hA.mulVec_eigenvectorBasis,
    smul_dotProduct, smul_eq_mul, sub_mul]

private def low (X : Matrix n n ℝ) (u v : n → ℝ) : ℝ :=
  (u ⬝ᵥ v)^2 + 2*(u ⬝ᵥ v)*((X *ᵥ (X *ᵥ u)) ⬝ᵥ v) -
    3/2*((X *ᵥ u) ⬝ᵥ v)^2 - 2*((X *ᵥ (X *ᵥ u)) ⬝ᵥ v)^2

private def high (X : Matrix n n ℝ) (u v : n → ℝ) : ℝ :=
  (u ⬝ᵥ v)^2 + (u ⬝ᵥ v)*((X *ᵥ u) ⬝ᵥ v) + 2*(u ⬝ᵥ v)*((X *ᵥ (X *ᵥ u)) ⬝ᵥ v) +
    3/2*((X *ᵥ u) ⬝ᵥ v)^2 + 2*((X *ᵥ (X *ᵥ u)) ⬝ᵥ v)^2

omit [DecidableEq n] in
private lemma low_swap (hX : X.IsHermitian) (u v : n → ℝ) : low X u v = low X v u := by
  unfold low
  have h₁ : (X *ᵥ u) ⬝ᵥ v = (X *ᵥ v) ⬝ᵥ u := (flip hX u v).trans (dotProduct_comm ..)
  have h₂ : (X *ᵥ (X *ᵥ u)) ⬝ᵥ v = (X *ᵥ (X *ᵥ v)) ⬝ᵥ u := by
    rw [flip hX, flip hX (X *ᵥ v), dotProduct_comm]
  rw [h₁, h₂, dotProduct_comm u v]

/-- A bound on the Euclidean norm of every matrix-vector product, squared. -/
def controls {m : Type*} [Fintype m] (D : Matrix m n ℝ) (b : ℝ) : Prop :=
  ∀ u : n → ℝ, (D *ᵥ u) ⬝ᵥ (D *ᵥ u) ≤ b * (u ⬝ᵥ u)

private lemma low_sum (hA : A.IsHermitian) (hX : X.IsHermitian) (hc : controls X (1/4))
    (u : n → ℝ) :
    u ⬝ᵥ u ≤ ∑ i, low X u (hA.eigenvectorBasis i).ofLp := by
  simp only [low, mul_assoc (2:ℝ) (u ⬝ᵥ _), sum_sub_distrib, sum_add_distrib,
    ← mul_sum, expand_sq, expand]
  rw [← flip hX u]
  linarith only [hc (X *ᵥ u)]

private lemma high_sum (hA : A.IsHermitian) (hX : X.IsHermitian) (hc : controls X (1/4))
    (u : n → ℝ) :
    ∑ i, high X u (hA.eigenvectorBasis i).ofLp ≤
      u ⬝ᵥ u + u ⬝ᵥ (X *ᵥ u) + 4 * ((X *ᵥ u) ⬝ᵥ (X *ᵥ u)) := by
  simp only [high, mul_assoc (2:ℝ) (u ⬝ᵥ _), sum_add_distrib, ← mul_sum, expand_sq, expand]
  rw [← flip hX u (X *ᵥ u)]
  linarith only [hc (X *ᵥ u)]

/-- One trace step. The norm restriction here is on the scaled increment. -/
theorem potential_add (hA : A.IsHermitian) (hX : X.IsHermitian) (hc : controls X (1/4)) :
    potential (hA.add hX) ≤
    potential hA + weighted hA (fun u ↦ u ⬝ᵥ (X *ᵥ u)) +
      4 * weighted hA (fun u ↦ (X *ᵥ u) ⬝ᵥ (X *ᵥ u)) := by
  let hB := hA.add hX
  let u (i : n) := (hA.eigenvectorBasis i).ofLp
  let v (j : n) := (hB.eigenvectorBasis j).ofLp
  calc
    potential hB ≤ ∑ j, ∑ i, Real.exp (hB.eigenvalues j) * low X (v j) (u i) := by
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      exact le_mul_of_one_le_right (Real.exp_pos _).le ((unit hB j).ge.trans
        (low_sum hA hX hc (v j)))
    _ ≤ ∑ i, ∑ j, Real.exp (hA.eigenvalues i) * high X (u i) (v j) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      rw [low_swap hX]
      exact mixed_scalar _ _ _ _ _ (jump hA hB rfl i j)
    _ ≤ _ := by
      unfold potential weighted
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (high_sum hB hX hc (u i)) (Real.exp_pos _).le).trans ?_
      have hu : u i ⬝ᵥ u i = 1 := unit hA i
      rw [hu]
      dsimp [u]
      exact le_of_eq (by ring)

end RotaRectangular.TraceBound
