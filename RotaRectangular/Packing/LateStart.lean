module

public import RotaRectangular.Packing.LateLaw

/-! The initial restriction in P9. Concentration of the dummy partners
is used before any subsequent updating of the hole. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Walk

namespace RotaPacking.Main

def precision : ℝ := 1 / 1000000

theorem precision_pos : 0 < precision := by unfold precision; norm_num
theorem precision_small : precision ≤ 1/2 := by unfold precision; norm_num

variable {n m l h : ℕ} {D : Finset (Fin m)} {G : Finset (Fin n) → Prop}
  {L : Fin m → Finset (Fin n)} {b B η z τ M C d : ℝ} {P : Law (Finset (Fin n))}

structure Initial (b z τ : ℝ) : Prop where
  log : 10 ≤ z
  scale : 0 < b
  slack : 0 < τ
  gap : gap switchCap z b ≤ precision/100
  weight : 10/b ≤ precision/100
  size : 2000000*z^2 ≤ precision^2 * τ * b

theorem initial_relative (dp : 0 < d) (p : 0 < τ)
    (target : |M - d*τ| ≤ d*(precision*τ)) (error : |C - M| ≤ precision*M) :
    |C * d⁻¹ - τ| ≤ 3*precision*τ := by
  have le : M ≤ 2*(d*τ) := by
    linarith [(abs_le.mp target).2,mul_le_mul_of_nonneg_left precision_small (mul_pos dp p).le,
      mul_pos dp p]
  rw [← div_eq_mul_inv,div_sub' dp.ne',abs_div,abs_of_pos dp,div_le_iff₀ dp]
  have e := abs_sub_le C M (d*τ)
  linarith [mul_le_mul_of_nonneg_left le precision_pos.le]

theorem Initial.exp (u : Initial b z τ) (bd : b/2 ≤ d)
    (target : |M - d*τ| ≤ d*(precision*τ))
    (depth : (h:ℝ)+2 ≤ 34*z) :
    2 * Real.exp (-(precision^2*M / (200*(h+2:ℝ)))) ≤ failure z := by
  have dp : 0 < d := (show 0 < b/2 by have := u.scale; positivity).trans_le bd
  have lo : τ*b/4 ≤ M := by
    linarith [(abs_le.mp target).1,mul_le_mul_of_nonneg_left precision_small
      (mul_pos dp u.slack).le,mul_le_mul_of_nonneg_left bd u.slack.le]
  have ge : 50*z ≤ precision^2*M / (200*(h+2:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left lo (sq_nonneg precision),u.size,
      mul_le_mul_of_nonneg_left depth (show 0 ≤ z by linarith [u.log]),sq_nonneg z]
  have two : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z,u.log]
  refine (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,failure,Real.exp_le_exp]
  linarith [u.log]

def firstError (τ : ℝ) (T : Finset (Fin n)) (x : Frame n m) :=
  3*precision*τ < |hits T (free x) * (T.card:ℝ)⁻¹ - τ|

theorem initial_tail (u : Initial b z τ)
    (r : Ready (fun j : ↥D => L j) G (10/b) (gap switchCap z b) l (switchDepth z))
    (ok : G univ) (marks : Marks P id (fun _ => 1) univ)
    (order : D.card < n)
    (load : ∀ y, |(1 - ∑ j : ↥D, weights (fun j : ↥D => L j) j y) - τ| ≤ precision*τ)
    (T : Finset (Fin n)) (bd : b/2 ≤ T.card) :
    (draw r P).pr (firstError τ T) ≤ failure z := by
  let d := padding ↥D (univ : Finset (Fin n))
  let V := full (fun j : ↥D => L j) univ d
  let F := dummy ↥D d
  let Z := T.map (allIn (Fin n))
  let m := target V F Z
  have dp : 0 < d := by simpa [padding,d] using Nat.sub_pos_of_lt order
  have closeness : |m - T.card*τ| ≤ T.card*(precision*τ) := by
    unfold m V F Z
    rw [target_full _ _ dp,show (T.card:ℝ)*τ = ∑ _ ∈ T, τ by simp,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    exact (sum_le_sum (fun y _ => load y)).trans_eq (by simp)
  have sz : 0 < (T.card:ℝ) :=
    (show 0 < b/2 by have := u.scale; positivity).trans_le bd
  have depth : (switchDepth z:ℝ)+2 ≤ 34*z := by
    have bnd := (depth_bounds (show 1 ≤ z by linarith [u.log])).2.2
    push_cast at bnd
    linarith [u.log]
  rw [unmarked r ok marks]
  have tail := dummy_tail (r.regular univ ok) (r.band univ ok)
    precision_pos.le (precision_small.trans (by norm_num)) u.gap u.weight F Z
  refine le_trans (Law.pr_mono _ ?_) (tail.trans (u.exp bd closeness depth))
  intro N hit
  by_contra! no
  apply not_lt_of_ge (initial_relative sz u.slack closeness (C:=hits T (free (outcome D N))) ?_) hit
  rw [← count_free]
  exact no.le

end RotaPacking.Main
