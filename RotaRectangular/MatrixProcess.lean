module

public import RotaRectangular.MatrixTrace

/-!
# A finite matrix martingale bound

Weights need no measurability assumptions. A history at step t determines the
current sum. Centering and conditional second moments are finite weighted sums
over the states having that history, including histories of weight zero.
-/
@[expose] public section
open Matrix Finset
noncomputable section
namespace RotaRectangular.TraceBound

variable {n Ω : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

/-- Spectral exponential sum, with a zero value off the symmetric matrices. -/
def trExp (A : Matrix n n ℝ) : ℝ :=
  open scoped Classical in
  if h : A.IsHermitian then potential h else 0

theorem trExp_of (h : A.IsHermitian) : trExp A = potential h := dite_eq_left h

theorem trExp_nonneg (A : Matrix n n ℝ) : 0 ≤ trExp A := by
  unfold trExp
  split
  · exact potential_nonneg _
  · exact le_rfl

@[simp] theorem trExp_zero : trExp (0 : Matrix n n ℝ) = (Fintype.card n : ℝ) := by
  have h : (0 : Matrix n n ℝ).IsHermitian := isHermitian_zero
  rw [trExp_of h]
  simp [potential, h.eigenvalues_eq_zero_iff.mpr rfl]

private lemma sum_weighted (h : A.IsHermitian) (s : Finset Ω) (w : Ω → ℝ)
    (f : Ω → (n → ℝ) → ℝ) :
    ∑ a ∈ s, w a * weighted h (f a) =
    weighted h (fun u ↦ ∑ a ∈ s, w a * f a u) := by
  unfold weighted
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  ring

/-- Conditional exponential estimate at a fixed history, for scaled matrices. -/
theorem one_step (s : Finset Ω) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hA : A.IsHermitian) (D : Ω → Matrix n n ℝ)
    (hD : ∀ a, (D a).IsHermitian) (hc : ∀ a, controls (D a) (1/4))
    (hm : ∀ u : n → ℝ, ∑ a ∈ s, w a * (u ⬝ᵥ (D a *ᵥ u)) = 0)
    (v : ℝ)
    (hv : ∀ u : n → ℝ, ∑ a ∈ s, w a * ((D a *ᵥ u) ⬝ᵥ (D a *ᵥ u)) ≤
      v * (∑ a ∈ s, w a) * (u ⬝ᵥ u)) :
    ∑ a ∈ s, w a * trExp (A + D a) ≤
    Real.exp (4*v) * ((∑ a ∈ s, w a) * trExp A) := by
  let l (a : Ω) (u : n → ℝ) := u ⬝ᵥ (D a *ᵥ u)
  let q (a : Ω) (u : n → ℝ) := (D a *ᵥ u) ⬝ᵥ (D a *ᵥ u)
  have hl : ∑ a ∈ s, w a * weighted hA (l a) = 0 := by
    rw [sum_weighted hA s w l]
    unfold weighted l
    simp only [hm, mul_zero, sum_const_zero]
  have hq : ∑ a ∈ s, w a * weighted hA (q a) ≤
      v * (∑ a ∈ s, w a) * potential hA := by
    rw [sum_weighted hA s w q]
    unfold weighted potential q
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := hv (hA.eigenvectorBasis i).ofLp
    rw [unit, mul_one] at hi
    rw [mul_comm (v * _)]
    exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
  calc
    _ ≤ ∑ a ∈ s, (w a * potential hA + w a * weighted hA (l a)
          + 4 * (w a * weighted hA (q a))) := by
      apply sum_le_sum
      intro a _
      rw [trExp_of (hA.add (hD a))]
      refine (mul_le_mul_of_nonneg_left (potential_add hA (hD a) (hc a)) (hw a)).trans ?_
      unfold l q
      exact le_of_eq (by ring)
    _ ≤ (4*v + 1) * ((∑ a ∈ s, w a) * potential hA) := by
      rw [sum_add_distrib, sum_add_distrib, hl, ← mul_sum, ← sum_mul]
      linarith only [hq]
    _ ≤ _ := by
      rw [trExp_of hA]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
        (mul_nonneg (sum_nonneg fun a _ ↦ hw a) (potential_nonneg _))

/-- A large Rayleigh quotient forces a large trace potential. -/
theorem rayleigh (hA : A.IsHermitian) {u : n → ℝ} {t : ℝ}
    (hu : 0 < u ⬝ᵥ u) (ht : t * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)) :
    Real.exp t ≤ trExp A := by
  rw [trExp_of hA]
  by_contra! h
  have hh (i : n) : hA.eigenvalues i < t := by
    rw [← Real.exp_lt_exp]
    exact lt_of_le_of_lt (single_le_sum (f := fun j ↦ Real.exp (hA.eigenvalues j))
      (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ i)) h
  let c (i : n) := u ⬝ᵥ (hA.eigenvectorBasis i).ofLp
  have hsum : ∑ i, c i ^ 2 = u ⬝ᵥ u := expand_sq hA u
  have hpos : ∃ i ∈ (univ : Finset n), 0 < c i ^ 2 := by
    obtain ⟨i, hi, hp⟩ := exists_ne_zero_of_sum_ne_zero (f := fun i ↦ c i ^ 2)
      (s := univ) (by rw [hsum]; exact hu.ne')
    exact ⟨i, hi, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp)⟩
  have hl : u ⬝ᵥ (A *ᵥ u) = ∑ i, hA.eigenvalues i * c i ^ 2 := by
    rw [← expand hA u (A *ᵥ u)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [flip hA, hA.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
    unfold c
    ring
  have hp : 0 < ∑ i, (t - hA.eigenvalues i) * c i ^ 2 := by
    obtain ⟨i, hi, hi'⟩ := hpos
    exact sum_pos' (fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hh j).le) (sq_nonneg _))
      ⟨i, hi, mul_pos (sub_pos.mpr (hh i)) hi'⟩
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum, ← hl] at hp
  linarith

section FiniteHistory
variable {κ : Type*} [Fintype Ω] [DecidableEq κ]

/-- All final outcomes with a given past. -/
def fiber (history : Ω → κ) (a : Ω) : Finset Ω :=
  univ.filter fun b ↦ history b = history a

lemma sum_le_of_fiber (history : Ω → κ) (f g : Ω → ℝ)
    (h : ∀ a, ∑ b ∈ fiber history a, f b ≤ ∑ b ∈ fiber history a, g b) :
    ∑ b, f b ≤ ∑ b, g b := by
  have ht : ∀ b ∈ (univ : Finset Ω), history b ∈ univ.image history :=
    fun _ hb ↦ mem_image_of_mem _ hb
  rw [← sum_fiberwise_of_maps_to ht f, ← sum_fiberwise_of_maps_to ht g]
  apply sum_le_sum
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact h a

/-- Iterate deterministic bounds for exponential potentials, fiber by fiber. -/
theorem iterate_bound (history : ℕ → Ω → κ) (w : Ω → ℝ)
    (P : ℕ → Ω → ℝ) (cost : ℕ → ℝ) (T : ℕ)
    (step : ∀ t < T, ∀ a,
      ∑ b ∈ fiber (history t) a, w b * P (t+1) b ≤
        Real.exp (cost t) * ∑ b ∈ fiber (history t) a, w b * P t b) :
    ∑ a, w a * P T a ≤ Real.exp (∑ t ∈ range T, cost t) * ∑ a, w a * P 0 a := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hs : ∑ b, w b * P (T+1) b ≤ Real.exp (cost T) * ∑ b, w b * P T b := by
      rw [mul_sum]
      apply sum_le_of_fiber (history T)
      intro a
      rw [← mul_sum]
      exact step T (Nat.lt_succ_self _) a
    refine hs.trans ((mul_le_mul_of_nonneg_left
      (ih (fun t ht ↦ step t (Nat.lt_succ_of_lt ht))) (Real.exp_pos _).le).trans ?_)
    rw [sum_range_succ, Real.exp_add, ← mul_assoc, mul_comm (Real.exp (cost T))]

/-- Exponential Markov inequality for both scalar and matrix sums. -/
theorem tail_bound (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a)
    (P : Ω → ℝ) (hP : ∀ a, 0 ≤ P a)
    (bad : Finset Ω) (threshold cost K : ℝ)
    (hbad : ∀ a ∈ bad, Real.exp threshold ≤ P a)
    (h : ∑ a, w a * P a ≤ Real.exp cost * K) :
    ∑ a ∈ bad, w a ≤ K * Real.exp (cost - threshold) := by
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos threshold), sum_mul]
  calc
    _ ≤ ∑ a ∈ bad, w a * P a :=
      sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hbad a ha) (hw _)
    _ ≤ ∑ a, w a * P a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ ↦ mul_nonneg (hw _) (hP _))
    _ ≤ _ := h.trans_eq (mul_comm _ _)

theorem matrix_process
    (history : ℕ → Ω → κ) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (S D : ℕ → Ω → Matrix n n ℝ) (v : ℕ → ℝ) (T : ℕ)
    (start : ∀ a, S 0 a = 0)
    (step : ∀ t < T, ∀ a, S (t+1) a = S t a + D t a)
    (past : ∀ t < T, ∀ a b, history t a = history t b → S t a = S t b)
    (hs : ∀ t ≤ T, ∀ a, (S t a).IsHermitian)
    (hd : ∀ t < T, ∀ a, (D t a).IsHermitian)
    (hc : ∀ t < T, ∀ a, controls (D t a) (1/4))
    (hm : ∀ t < T, ∀ a, ∀ u : n → ℝ,
      ∑ b ∈ fiber (history t) a, w b * (u ⬝ᵥ (D t b *ᵥ u)) = 0)
    (hv : ∀ t < T, ∀ a, ∀ u : n → ℝ,
      ∑ b ∈ fiber (history t) a, w b * ((D t b *ᵥ u) ⬝ᵥ (D t b *ᵥ u)) ≤
        v t * (∑ b ∈ fiber (history t) a, w b) * (u ⬝ᵥ u)) :
    ∑ a, w a * trExp (S T a) ≤
      Real.exp (4 * ∑ t ∈ range T, v t) * (Fintype.card n : ℝ) := by
  let P (t : ℕ) (a : Ω) := trExp (S t a)
  have he (t : ℕ) (ht : t < T) (a : Ω) :
      ∑ b ∈ fiber (history t) a, w b * P (t+1) b ≤
        Real.exp (4 * v t) * ∑ b ∈ fiber (history t) a, w b * P t b := by
    have hb (b : Ω) (h : b ∈ fiber (history t) a) :
        S t b = S t a := past t ht b a (mem_filter.mp h).2
    calc
      _ = ∑ b ∈ fiber (history t) a, w b * trExp (S t a + D t b) := by
        apply sum_congr rfl
        intro b h
        unfold P
        rw [step t ht, hb b h]
      _ ≤ _ := (one_step (fiber (history t) a) w hw (hs t ht.le a) (D t) (hd t ht) (hc t ht)
        (hm t ht a) (v t) (hv t ht a)).trans_eq (by
          rw [sum_mul]
          congr 1
          apply sum_congr rfl
          intro b h
          unfold P
          rw [hb b h])
  have h := iterate_bound history w P (fun t ↦ 4 * v t) T he
  simpa only [P, start, trExp_zero, ← sum_mul, hw1, one_mul, ← mul_sum] using h

/-- The finite, one-sided upper tail. The sum matrices can include stopped paths. -/
theorem matrix_rayleigh_tail
    (history : ℕ → Ω → κ) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (S D : ℕ → Ω → Matrix n n ℝ) (v : ℕ → ℝ) (T : ℕ)
    (start : ∀ a, S 0 a = 0)
    (step : ∀ t < T, ∀ a, S (t+1) a = S t a + D t a)
    (past : ∀ t < T, ∀ a b, history t a = history t b → S t a = S t b)
    (hs : ∀ t ≤ T, ∀ a, (S t a).IsHermitian)
    (hd : ∀ t < T, ∀ a, (D t a).IsHermitian)
    (hc : ∀ t < T, ∀ a, controls (D t a) (1/4))
    (hm : ∀ t < T, ∀ a, ∀ u : n → ℝ,
      ∑ b ∈ fiber (history t) a, w b * (u ⬝ᵥ (D t b *ᵥ u)) = 0)
    (hv : ∀ t < T, ∀ a, ∀ u : n → ℝ,
      ∑ b ∈ fiber (history t) a, w b * ((D t b *ᵥ u) ⬝ᵥ (D t b *ᵥ u)) ≤
        v t * (∑ b ∈ fiber (history t) a, w b) * (u ⬝ᵥ u))
    (bad : Finset Ω) (threshold : ℝ)
    (hit : ∀ a ∈ bad, ∃ u : n → ℝ, 0 < u ⬝ᵥ u ∧
      threshold * (u ⬝ᵥ u) ≤ u ⬝ᵥ (S T a *ᵥ u)) :
    ∑ a ∈ bad, w a ≤ (Fintype.card n : ℝ) *
      Real.exp (4 * ∑ t ∈ range T, v t - threshold) := by
  refine tail_bound w hw (fun a ↦ trExp (S T a)) (fun _ ↦ trExp_nonneg _)
    bad threshold _ _ ?_
    (matrix_process history w hw hw1 S D v T start step past hs hd hc hm hv)
  intro a ha
  obtain ⟨u, hu, ht⟩ := hit a ha
  exact rayleigh (hs T le_rfl a) hu ht

end FiniteHistory

end RotaRectangular.TraceBound
