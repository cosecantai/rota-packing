module

public import RotaRectangular.MatrixProcess

/-!
# Concentration for rectangular real matrices

Use the symmetric dilation on the disjoint union of the index sets.
Conditional variance bounds are required in both directions.
-/
@[expose] public section
open Matrix Finset
noncomputable section
namespace RotaRectangular.TraceBound

variable {m n Ω κ : Type*} {D : Matrix m n ℝ}

/-- The self-adjoint dilation of a rectangular matrix. -/
def dilate (D : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  fromBlocks 0 D Dᵀ 0

lemma dilate_symm (D : Matrix m n ℝ) : (dilate D).IsHermitian := by
  unfold IsHermitian dilate
  simp only [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_zero,
    transpose_transpose]

lemma dilate_add (A D : Matrix m n ℝ) : dilate (A+D) = dilate A + dilate D := by
  simp [dilate, fromBlocks_add]

lemma dilate_zero : dilate (0 : Matrix m n ℝ) = 0 := by
  simp [dilate, fromBlocks_zero]

variable [Fintype m] [Fintype n]

lemma dot_split (x y : m ⊕ n → ℝ) :
    x ⬝ᵥ y = (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) :=
  Fintype.sum_sum_type _

lemma dot_dilate (D : Matrix m n ℝ) (x : m ⊕ n → ℝ) :
    x ⬝ᵥ (dilate D *ᵥ x) =
      2 * ((x ∘ Sum.inl) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr))) := by
  rw [dot_split, dilate, fromBlocks_mulVec]
  simp only [zero_mulVec, zero_add, add_zero, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm _ (_ ᵥ* D), two_mul]

lemma sq_dilate (D : Matrix m n ℝ) (x : m ⊕ n → ℝ) :
    (dilate D *ᵥ x) ⬝ᵥ (dilate D *ᵥ x) =
      (D *ᵥ (x ∘ Sum.inr)) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) +
      (Dᵀ *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (Dᵀ *ᵥ (x ∘ Sum.inl)) := by
  rw [dot_split, dilate, fromBlocks_mulVec]
  simp only [zero_mulVec, zero_add, add_zero, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

lemma scaled_sq {ι : Type*} [Fintype ι] (θ : ℝ) (A : Matrix ι n ℝ) (x : n → ℝ) :
    ((θ • A) *ᵥ x) ⬝ᵥ ((θ • A) *ᵥ x) = θ^2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
  rw [smul_mulVec, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, pow_two, mul_assoc]

lemma dot_pos (x : n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, mem_univ i, mul_self_pos.mpr hi⟩

lemma dot_nn (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

lemma dilate_controls {L θ : ℝ} (hL : controls D (L^2)) (hT : controls Dᵀ (L^2))
    (hr : θ^2 * L^2 ≤ 1/4) :
    controls (θ • dilate D) (1/4) := by
  intro x
  rw [scaled_sq, sq_dilate]
  calc
    _ ≤ θ^2 * (L^2 * (x ⬝ᵥ x)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [dot_split x x, mul_add, add_comm (L^2 * _)]
      exact add_le_add (hL _) (hT _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr (dot_nn _)

lemma dilate_hit (D : Matrix m n ℝ) {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ)
    (u : n → ℝ) (hu : u ≠ 0)
    (hd : t^2 * (u ⬝ᵥ u) ≤ (D *ᵥ u) ⬝ᵥ (D *ᵥ u)) :
    ∃ x : m ⊕ n → ℝ, 0 < x ⬝ᵥ x ∧ (θ*t) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((θ • dilate D) *ᵥ x) := by
  let x := Sum.elim (D *ᵥ u) (t • u)
  have hs : x ⬝ᵥ x = (D *ᵥ u) ⬝ᵥ (D *ᵥ u) + t^2 * (u ⬝ᵥ u) := by
    rw [dot_split]
    change _ + (t • u) ⬝ᵥ (t • u) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_two, mul_assoc]
    rfl
  refine ⟨x, ?_, ?_⟩
  · rw [hs]
    exact add_pos_of_nonneg_of_pos (dot_nn _) (mul_pos (pow_pos ht _) (dot_pos u hu))
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dot_dilate, hs]
    change _ ≤ θ * (2 * ((D *ᵥ u) ⬝ᵥ (D *ᵥ (t • u))))
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hθ ht.le)]


variable [Fintype Ω] [DecidableEq κ] [DecidableEq m] [DecidableEq n]

/-- Exponential upper tail for the Euclidean operator norm of a rectangular
martingale with deterministic bounds on both conditional second moments. -/
theorem rect_tail
    (history : ℕ → Ω → κ) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (S D : ℕ → Ω → Matrix m n ℝ) (v : ℕ → ℝ) (T : ℕ)
    (start : ∀ a, S 0 a = 0)
    (step : ∀ t < T, ∀ a, S (t+1) a = S t a + D t a)
    (past : ∀ t < T, ∀ a b, history t a = history t b → S t a = S t b)
    (L θ : ℝ) (hθ : 0 ≤ θ) (hr : θ^2 * L^2 ≤ 1/4)
    (hc : ∀ t < T, ∀ a, controls (D t a) (L^2) ∧ controls (D t a)ᵀ (L^2))
    (hm : ∀ t < T, ∀ a, ∀ (u : m → ℝ) (z : n → ℝ),
      ∑ b ∈ fiber (history t) a, w b * (u ⬝ᵥ (D t b *ᵥ z)) = 0)
    (hv : ∀ t < T, ∀ a, ∀ u : n → ℝ,
      ∑ b ∈ fiber (history t) a, w b * ((D t b *ᵥ u) ⬝ᵥ (D t b *ᵥ u)) ≤
        v t * (∑ b ∈ fiber (history t) a, w b) * (u ⬝ᵥ u))
    (hv' : ∀ t < T, ∀ a, ∀ u : m → ℝ,
      ∑ b ∈ fiber (history t) a, w b * (((D t b)ᵀ *ᵥ u) ⬝ᵥ ((D t b)ᵀ *ᵥ u)) ≤
        v t * (∑ b ∈ fiber (history t) a, w b) * (u ⬝ᵥ u))
    (bad : Finset Ω) (s : ℝ) (ht : 0 < s)
    (hit : ∀ a ∈ bad, ∃ u : n → ℝ, u ≠ 0 ∧
      s^2 * (u ⬝ᵥ u) ≤ (S T a *ᵥ u) ⬝ᵥ (S T a *ᵥ u)) :
    ∑ a ∈ bad, w a ≤ ((Fintype.card m : ℝ) + Fintype.card n) *
      Real.exp (4 * (θ^2 * ∑ t ∈ range T, v t) - θ*s) := by
  have hsa (M : Matrix m n ℝ) : (θ • dilate M).IsHermitian :=
    (dilate_symm M).smul (show IsSelfAdjoint θ by exact star_trivial _)
  rw [mul_sum (a := θ^2), ← Nat.cast_add, ← Fintype.card_sum]
  refine matrix_rayleigh_tail history w hw hw1 (fun t a ↦ θ • dilate (S t a))
    (fun t a ↦ θ • dilate (D t a)) (fun t ↦ θ^2 * v t) T ?_ ?_ ?_
    (fun _ _ _ ↦ hsa _) (fun _ _ _ ↦ hsa _) ?_ ?_ ?_ bad (θ*s) ?_
  · intro a
    rw [start, dilate_zero, smul_zero]
  · intro t h a
    rw [step t h, dilate_add, smul_add]
  · intro t h a b hab
    rw [past t h a b hab]
  · intro t h a
    exact dilate_controls (hc t h a).1 (hc t h a).2 hr
  · intro t h a u
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, dot_dilate]
    convert congrArg (fun z ↦ θ * (2 * z)) (hm t h a (u ∘ Sum.inl) (u ∘ Sum.inr)) using 1
    · rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro b _
      ring
    · simp
  · intro t h a u
    simp only [scaled_sq, sq_dilate]
    have hh := add_le_add (hv t h a (u ∘ Sum.inr)) (hv' t h a (u ∘ Sum.inl))
    rw [← sum_add_distrib, ← mul_add, add_comm (_ ⬝ᵥ _), ← dot_split] at hh
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (sq_nonneg θ)).trans_eq ?_)
    · rw [mul_sum]
      apply sum_le_sum
      intro b _
      exact le_of_eq (by ring)
    · ring
  · intro a ha
    obtain ⟨u, hu, hd⟩ := hit a ha
    exact dilate_hit _ ht hθ u hu hd

end RotaRectangular.TraceBound
