module

public import RotaRectangular.Packing.Coins

/-! Centered tail estimates for inhomogeneous independent indicators.
The weights may have either sign and zero means are permitted. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Marks

variable {Y Ω : Type*} [Fintype Ω] [DecidableEq Y]
  {P : Law Ω} {X : Ω → Finset Y} {p : Y → ℝ} {D T : Finset Y}
  {q e c : ℝ} {A : Ω → Prop}

theorem weighted (h : Marks P X p D) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1)
    (sub : T ⊆ D) (w : Y → ℝ) (small : ∀ y ∈ T, |w y| ≤ 1)
    (hit : ∀ a, A a → c + (∑ y ∈ T, p y * w y) ≤ mass w (T ∩ X a)) :
    P.pr A ≤ Real.exp ((∑ y ∈ T, p y * (w y)^2) - c) := by
  have bound : P.mean (fun a => Real.exp (mass w (T ∩ X a))) ≤
      Real.exp (∑ y ∈ T, p y * (Real.exp (w y) - 1)) := by
    simpa using h.moment_le hp w (empty_subset D) sub (disjoint_empty_left _)
  refine ((P.exp_markov hit).trans (mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have err (y : Y) (hy : y ∈ T) :
      p y * (Real.exp (w y) - 1) ≤ p y * w y + p y * (w y)^2 := by
    have d := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (small y hy))).2
    linarith [mul_le_mul_of_nonneg_left d (hp y).1]
  have up := sum_le_sum err
  rw [sum_add_distrib] at up
  linarith

theorem linear (h : Marks P X p D) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1)
    (sub : T ⊆ D) {t : ℝ} (small : |t| ≤ 1)
    (hit : ∀ a, A a → c ≤ t * (hits T (X a) - mass p T)) :
    P.pr A ≤ Real.exp (mass p T * t^2 - c) := by
  have raw (a : Ω) (ha : A a) : c + ∑ y ∈ T, p y * t ≤
      mass (fun _ => t) (T ∩ X a) := by
    have d := hit a ha
    rw [hits,mass] at d
    simp only [mass,sum_const,nsmul_eq_mul,← sum_mul]
    linarith
  simpa only [mass,← sum_mul] using h.weighted hp sub (fun _ => t) (fun _ _ => small) raw

theorem absolute (h : Marks P X p D) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1)
    (sub : T ⊆ D) {t : ℝ} (nn : 0 ≤ t) (small : t ≤ 1) (b : ℝ) :
    P.pr (fun a => b ≤ |hits T (X a) - mass p T|) ≤
      2 * Real.exp (mass p T * t^2 - t*b) := by
  let f (a : Ω) := hits T (X a) - mass p T
  have hi : P.pr (fun a => b ≤ f a) ≤ Real.exp (mass p T * t^2 - t*b) :=
    h.linear hp sub (by rwa [abs_of_nonneg nn]) (fun _ ha => mul_le_mul_of_nonneg_left ha nn)
  have lo : P.pr (fun a => b ≤ -f a) ≤ Real.exp (mass p T * (-t)^2 - t*b) :=
    h.linear hp sub (by rwa [abs_neg,abs_of_nonneg nn]) (fun a ha => by
      rw [neg_mul,← mul_neg]; exact mul_le_mul_of_nonneg_left ha nn)
  rw [neg_sq] at lo
  rw [two_mul]
  exact (P.union_two (fun _ ha => le_abs.mp ha)).trans (add_le_add hi lo)

theorem absolute_count (h : Marks P X (fun _ => q) D) (hp : 0 ≤ q ∧ q ≤ 1)
    (sub : T ⊆ D) (nn : 0 ≤ e) (small : e ≤ 1) :
    P.pr (fun a => e * T.card ≤ |hits T (X a) - T.card * q|) ≤
      2 * Real.exp (-(e^2 * T.card / 4)) := by
  have up := h.absolute (fun _ => hp) sub (show 0 ≤ e/2 by positivity)
    (by linarith) (e*T.card)
  simp only [mass,sum_const,nsmul_eq_mul] at up
  refine up.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  linarith [mul_le_mul_of_nonneg_right hp.2
    (mul_nonneg (sq_nonneg e) (Nat.cast_nonneg (α:=ℝ) T.card))]

theorem relative_count (h : Marks P X p D) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1)
    (sub : T ⊆ D) (nn : 0 ≤ e) (small : e ≤ 1) :
    P.pr (fun a => e * mass p T ≤ |hits T (X a) - mass p T|) ≤
      2 * Real.exp (-(e^2 * mass p T / 4)) := by
  refine (h.absolute hp sub (show 0 ≤ e/2 by positivity) (by linarith) _).trans_eq ?_
  ring_nf

end RotaPacking.Marks
