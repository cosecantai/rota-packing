module

public import RotaRectangular.Packing.Prescribe

/-! Completing a left-stochastic matrix by identical dummy rows. On
zero-sum inputs the dummy values sum to the negative of the active ones.
Cauchy–Schwarz bounds their squared norm by the active block alone. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound

namespace RotaPacking.Walk

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : Matrix X Y ℝ}
  {d : ℕ} {γ J B : ℝ}

def slack (A : Matrix X Y ℝ) (y : Y) := 1 - ∑ x, A x y

def complete (A : Matrix X Y ℝ) (d : ℕ) : Matrix (X ⊕ Fin d) Y ℝ :=
  Matrix.of fun i y => Sum.elim (fun x => A x y) (fun _ => slack A y / d) i

omit [Fintype Y] in
@[simp] theorem complete_active (A : Matrix X Y ℝ) (d : ℕ) (x : X) (y : Y) :
    complete A d (.inl x) y = A x y := rfl

omit [Fintype Y] in
@[simp] theorem complete_dummy (A : Matrix X Y ℝ) (d : ℕ) (i : Fin d) (y : Y) :
    complete A d (.inr i) y = slack A y / d := rfl

theorem slack_sum (row : ∀ x, ∑ y, A x y = 1)
    (size : Fintype.card X + d = Fintype.card Y) :
    ∑ y, slack A y = d := by
  unfold slack
  rw [sum_sub_distrib,sum_comm]
  simp [row,← size]

theorem complete_stochastic (row : ∀ x, ∑ y, A x y = 1)
    (nn : ∀ x y, 0 ≤ A x y) (free : ∀ y, 0 ≤ slack A y)
    (size : Fintype.card X + d = Fintype.card Y) (pos : 0 < d) :
    Stochastic (complete A d) := by
  have nz : (d:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  constructor
  · intro i y
    cases i with
    | inl x => exact nn x y
    | inr x => exact div_nonneg (free y) (by positivity)
  · intro i
    cases i with
    | inl x => exact row x
    | inr x => simp_rw [complete_dummy,← sum_div,slack_sum row size,div_self nz]
  · intro y
    rw [Fintype.sum_sum_type]
    simp only [complete_active,complete_dummy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ nz,slack]
    ring

omit [Fintype Y] in
theorem dummy_total (A : Matrix X Y ℝ) (d : ℕ) (y : Y) :
    ∑ i : Fin d, complete A d (.inr i) y = d * (slack A y / d) := by simp

theorem Stochastic.sum_values (s : Stochastic A) (v : Y → ℝ) :
    ∑ x, (A *ᵥ v) x = ∑ y, v y := by
  simp only [mulVec,dotProduct]
  rw [sum_comm]
  simp_rw [← sum_mul,s.col,one_mul]

def centeredBound (A : Matrix X Y ℝ) (γ : ℝ) :=
  ∀ v : Y → ℝ, (∑ y, v y) = 0 → (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ γ * (v ⬝ᵥ v)

theorem centered_complete (s : Stochastic (complete A d)) (pos : 0 < d)
    (norm : centeredBound A γ) (small : 4 * (Fintype.card X + (d:ℝ)) * γ ≤ d) :
    centeredBound (complete A d) (1/4) := by
  intro v zero
  let c := ∑ y, (slack A y / d) * v y
  have l (x : X) : (complete A d *ᵥ v) (.inl x) = (A *ᵥ v) x := rfl
  have u (x : Fin d) : (complete A d *ᵥ v) (.inr x) = c := rfl
  have eq := (s.sum_values v).trans zero
  rw [Fintype.sum_sum_type] at eq
  simp only [l,u,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  have cs : (∑ x, (A *ᵥ v) x)^2 ≤ Fintype.card X * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    simpa [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) (A *ᵥ v)
  rw [show (∑ x, (A *ᵥ v) x) = -(d*c) from eq_neg_of_add_eq_zero_left eq] at cs
  rw [dot_split]
  have sq : ((complete A d *ᵥ v) ∘ Sum.inr) ⬝ᵥ ((complete A d *ᵥ v) ∘ Sum.inr) = d*c^2 := by
    simp [dotProduct,u,pow_two]
  rw [sq]
  change (A *ᵥ v) ⬝ᵥ (A *ᵥ v) + _ ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  have e := mul_le_mul_of_nonneg_left (norm v zero)
    (show 0 ≤ Fintype.card X + (d:ℝ) by positivity)
  have f := mul_le_mul_of_nonneg_right small (dot_nn v)
  linarith

omit [Fintype X] in
theorem demean (mass : Fintype.card Y * J = 1) (v : Y → ℝ) :
    let c := J * ∑ y, v y
    let v' := fun y => v y - c
    (∑ y, v' y) = 0 ∧ v' ⬝ᵥ v' ≤ v ⬝ᵥ v := by
  let c := J * ∑ y, v y
  have cc : Fintype.card Y * c = ∑ y, v y := by rw [show c = _ from rfl,← mul_assoc,mass,one_mul]
  change (∑ y, (v y - c)) = 0 ∧ _
  constructor
  · rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,cc,sub_self]
  · change (∑ y, (v y-c)*(v y-c)) ≤ ∑ y, v y * v y
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    rw [← cc]
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card Y)) (sq_nonneg c)]

theorem centered_controls (row : ∀ x, ∑ y, A x y = 1) (mass : Fintype.card Y * J = 1)
    (norm : centeredBound A γ) (nn : 0 ≤ γ) :
    controls (A - flat X Y J) γ := by
  intro v
  let c := J * ∑ y, v y
  let v' := fun y => v y - c
  have eq : (A - flat X Y J) *ᵥ v = A *ᵥ v' := by
    funext x
    change (∑ y, (A x y-J) * v y) = ∑ y, A x y * (v y-c)
    simp only [sub_mul,mul_sub,
      sum_sub_distrib,← mul_sum,← sum_mul,row,one_mul,c]
  rw [eq]
  exact (norm _ (demean mass v).1).trans (mul_le_mul_of_nonneg_left (demean mass v).2 nn)

theorem complete_regular (row : ∀ x, ∑ y, A x y = 1)
    (nn : ∀ x y, 0 ≤ A x y) (free : ∀ y, 0 ≤ slack A y)
    (size : Fintype.card X + d = Fintype.card Y) (pos : 0 < d)
    (norm : centeredBound A γ) (small : 4 * (Fintype.card X + (d:ℝ)) * γ ≤ d)
    (active : ∀ x y, A x y ≤ B) (dummy : ∀ y, slack A y / d ≤ B) (bn : 0 ≤ B) :
    Regular (complete A d) B (Fintype.card Y : ℝ)⁻¹ := by
  have s := complete_stochastic row nn free size pos
  have n : 0 < Fintype.card Y := by omega
  have mass : (Fintype.card Y:ℝ) * (Fintype.card Y:ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  refine ⟨s,?_,centered_controls s.row mass (centered_complete s pos norm small) (by norm_num),
    ?_,by positivity,bn⟩
  · rintro (x|i) y
    · exact active x y
    · exact dummy y
  · simpa [Fintype.card_sum,size] using mass

end RotaPacking.Walk
