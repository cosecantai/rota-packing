module

public import RotaRectangular.Packing.DummyTilt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A finite moment-generating function estimate from the derivative
of the weighted partition sum. This version does not need logarithms. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

theorem mgf_bound {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t, 0 ≤ t → t ≤ a → (∑ M, w M * Real.exp (t * X M) * X M) ≤ 0) :
    (∑ M, w M * Real.exp (a * X M)) ≤ ∑ M, w M := by
  let F := fun t : ℝ => ∑ M, w M * Real.exp (t * X M)
  let G := fun t : ℝ => ∑ M, w M * Real.exp (t * X M) * X M
  have diff (t : ℝ) : HasDerivAt F (G t) t := by
    refine HasDerivAt.fun_sum (u := univ)
      (A := fun M t => w M * Real.exp (t * X M))
      (A' := fun M => w M * Real.exp (t * X M) * X M) ?_
    intro M _
    simpa [mul_assoc] using (((hasDerivAt_id' t).mul_const (X M)).exp.const_mul (w M))
  have anti : AntitoneOn F (Set.Icc 0 a) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun t _ => (diff t).continuousAt.continuousWithinAt)
      (fun t _ => (diff t).hasDerivWithinAt)
    intro t ht
    exact h t (interior_subset ht).1 (interior_subset ht).2
  simpa [F] using anti ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d l : ℕ} {B J η ε t : ℝ}
  {X : (E ≃ Y) → ℝ} {A : (E ≃ Y) → Prop}

theorem matching_mgf (s : Stochastic P) (ht : 0 ≤ t)
    (h : ∀ u, 0 ≤ u → u ≤ t → (∑ M, matchingWeight P M * expTilt u X M * X M) ≤ 0) :
    (matching s).mean (expTilt t X) ≤ 1 := by
  have den := s.total_pos (f := fun _ => 1) (fun _ => one_pos)
  change (∑ M, matchingWeight P M * 1 / totalWeight P (fun _ => 1) * expTilt t X M) ≤ 1
  simp_rw [div_mul_eq_mul_div,← sum_div]
  rw [div_le_iff₀ den,one_mul]
  simpa [totalWeight,expTilt] using mgf_bound (matchingWeight P) X ht h

theorem dummy_upper (r : Regular P B J) (a : Band B J η l d) (e : 0 ≤ ε)
    (u : ε ≤ 1) (s : η ≤ ε/100) (b : B ≤ ε/100)
    (tn : 0 ≤ t) (ts : t * (d + 2 : ℝ) ≤ ε/100) (D : Finset E) (T : Finset Y)
    (hit : ∀ M, A M → (1 + ε) * target P D T ≤ count D T M) :
    (matching r.toStochastic).pr A ≤ Real.exp (-(t * (ε/2 * target P D T))) := by
  let X := fun M => count D T M - (1 + ε/2) * target P D T
  have lip (M : E ≃ Y) (x : E) (p : Fin (d+1) → E) :
      |X (switch x p M) - X M| ≤ (d : ℝ) + 2 := by
    simpa [X] using count_switch D T M x p
  have mgf : (matching r.toStochastic).mean (expTilt t X) ≤ 1 := by
    refine matching_mgf _ tn (fun v hv hv' => ?_)
    have bd := (abs_le.mp (tilt_count r a e u s b hv
      ((mul_le_mul_of_nonneg_right hv' (by positivity)).trans ts) lip D T)).2
    unfold totalWeight at bd
    dsimp only [X]
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    dsimp only [X] at bd
    linarith
  have bound (M : E ≃ Y) (h : A M) : t * (ε/2 * target P D T) ≤ t * X M := by
    refine mul_le_mul_of_nonneg_left ?_ tn
    unfold X
    linarith [hit M h]
  refine ((matching r.toStochastic).exp_markov bound).trans ?_
  delta expTilt at mgf
  simpa only [one_mul] using mul_le_mul_of_nonneg_right mgf
    (Real.exp_pos (-(t * (ε/2 * target P D T)))).le

theorem dummy_lower (r : Regular P B J) (a : Band B J η l d) (e : 0 ≤ ε)
    (u : ε ≤ 1) (s : η ≤ ε/100) (b : B ≤ ε/100)
    (tn : 0 ≤ t) (ts : t * (d + 2 : ℝ) ≤ ε/100) (D : Finset E) (T : Finset Y)
    (hit : ∀ M, A M → count D T M ≤ (1 - ε) * target P D T) :
    (matching r.toStochastic).pr A ≤ Real.exp (-(t * (ε/2 * target P D T))) := by
  let X := fun M => (1 - ε/2) * target P D T - count D T M
  have lip (M : E ≃ Y) (x : E) (p : Fin (d+1) → E) :
      |X (switch x p M) - X M| ≤ (d : ℝ) + 2 := by
    simpa [X,abs_sub_comm] using count_switch D T M x p
  have mgf : (matching r.toStochastic).mean (expTilt t X) ≤ 1 := by
    refine matching_mgf _ tn (fun v hv hv' => ?_)
    have bd := (abs_le.mp (tilt_count r a e u s b hv
      ((mul_le_mul_of_nonneg_right hv' (by positivity)).trans ts) lip D T)).1
    unfold totalWeight at bd
    dsimp only [X]
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    dsimp only [X] at bd
    linarith
  have bound (M : E ≃ Y) (h : A M) : t * (ε/2 * target P D T) ≤ t * X M := by
    refine mul_le_mul_of_nonneg_left ?_ tn
    unfold X
    linarith [hit M h]
  refine ((matching r.toStochastic).exp_markov bound).trans ?_
  delta expTilt at mgf
  simpa only [one_mul] using mul_le_mul_of_nonneg_right mgf
    (Real.exp_pos (-(t * (ε/2 * target P D T)))).le

theorem dummy_tail (r : Regular P B J) (a : Band B J η l d) (e : 0 ≤ ε)
    (u : ε ≤ 1) (s : η ≤ ε/100) (b : B ≤ ε/100) (D : Finset E) (T : Finset Y) :
    (matching r.toStochastic).pr (fun M =>
      ε * target P D T ≤ |count D T M - target P D T|) ≤
      2 * Real.exp (-(ε^2 * target P D T / (200 * (d+2 : ℝ)))) := by
  let t := ε / (100 * (d + 2 : ℝ))
  have tn : 0 ≤ t := by unfold t; positivity
  have ts : t * (d + 2 : ℝ) ≤ ε/100 := by unfold t; apply le_of_eq; field_simp
  have cover (M : E ≃ Y) (h : ε * target P D T ≤ |count D T M - target P D T|) :
      (1 + ε) * target P D T ≤ count D T M ∨ count D T M ≤ (1 - ε) * target P D T := by
    rcases le_abs.mp h with h | h
    · left; linarith
    · right; linarith
  have eq : ε^2 * target P D T / (200 * (d+2 : ℝ)) = t * (ε/2 * target P D T) := by
    unfold t
    field_simp
    ring
  rw [eq,two_mul]
  exact ((matching r.toStochastic).union_two cover).trans
    (add_le_add (dummy_upper r a e u s b tn ts D T (fun _ h => h))
      (dummy_lower r a e u s b tn ts D T (fun _ h => h)))

end RotaPacking.Walk
