module

public import RotaRectangular.Packing.DensityScale

/-! Relative precision at the terminal rank follows from the
density-rank product. The same inequality controls the larger
rectangular error with normalization √(density × slack). -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main

namespace RotaPacking.Design.Scene

variable {n : ℕ} {s : Size n} (w : Scene s) {i : Fin n} {τ J : ℝ}

theorem relative_root (i : Fin n) (nn : 0 ≤ τ) :
    K/2*Real.sqrt (τ*(s.z/s.r)) ≤ Real.sqrt (Main.density w.A i*τ) := by
  have d := w.pos i
  have zp := s.zp
  have rp := s.rp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have low : K^2/4 * (s.z/s.r) ≤ Main.density w.A i := by
    rw [← mul_div_assoc,div_le_iff₀ rp]
    exact w.dense i
  linarith [mul_le_mul_of_nonneg_right low nn]

theorem relative (i : Fin n) (nn : 0 ≤ τ) :
    42*tolerance c0*Real.sqrt (τ*(s.z/s.r)) ≤ precision*Real.sqrt (Main.density w.A i*τ) := by
  have h : 42*tolerance c0 ≤ precision*(K/2) := by
    unfold precision K; linarith [tol_pos]
  have u := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (τ*(s.z/s.r)))
  linarith [mul_le_mul_of_nonneg_left (w.relative_root i nn) precision_pos.le]

theorem smaller (h : Main.density w.A i ≤ τ) :
    s.z/s.r ≤ Real.sqrt (τ*(s.z/s.r)) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((w.sqrt_min i).trans h) (div_pos s.zp s.rp).le

theorem deviation_end (i : Fin n) :
    Main.deviation c0 s.z s.r (Main.density w.A i) ≤ precision*Main.density w.A i := by
  have z := w.relative i (w.pos i).le
  rw [← sq,Real.sqrt_sq (w.pos i).le] at z
  have h := w.smaller (i:=i) le_rfl
  have y := mul_nonneg tol_pos.le
    (Real.sqrt_nonneg (Main.density w.A i*(s.z/s.r)))
  unfold Main.deviation
  linarith [mul_le_mul_of_nonneg_left h tol_pos.le]

theorem start (i : Fin n) : tolerance c0 * s.root i.val ≤ precision*Main.density w.A i := by
  have h : tolerance c0 ≤ precision*(K/4) := by unfold precision K; linarith [tol_pos]
  linarith [mul_le_mul_of_nonneg_right h (s.root_pos i.val).le,
    mul_le_mul_of_nonneg_left (w.low i) precision_pos.le]

theorem start_sqrt (i : Fin n) :
    tolerance c0*s.root i.val ≤ precision*Real.sqrt (Main.density w.A i*slack w.A i) := by
  refine (w.start i).trans (mul_le_mul_of_nonneg_left ?_ precision_pos.le)
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul_of_nonneg_left (w.sub i) (w.pos i).le

theorem end_error (i : Fin n) (nn : 0 ≤ J) (hj : J ≤ 40) :
    error s.z c0 s.r (2*slack w.A i) J ≤
      precision*Real.sqrt (Main.density w.A i*slack w.A i) := by
  have zp := s.zp
  have rp := s.rp
  have tp := w.sp i
  have e : Real.sqrt (2*slack w.A i*(s.z/s.r)) ≤
      2*Real.sqrt (slack w.A i*(s.z/s.r)) := by
    rw [mul_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff];norm_num)
      (Real.sqrt_nonneg _)
  have c : coefficient c0 ≤ tolerance c0 := by
    unfold tolerance
    nlinarith [coefficient_large c0_nn]
  have t := w.smaller (w.sub i)
  have v := error_bound zp.le c0_nn rp (show 0 ≤ 2*slack w.A i by positivity)
    (by linarith [slack_le w.A i]) (s.b_end ▸ s.b_large n) nn
  refine v.trans (le_trans ?_ (w.relative i tp.le))
  have q := mul_le_mul hj t (div_pos zp rp).le (by norm_num)
  rw [mul_assoc (42:ℝ)]
  rw [mul_left_comm (42:ℝ)]
  exact mul_le_mul c (by linarith) (by positivity) tol_pos.le

theorem end_left (i : Fin n) :
    error s.z c0 s.r (2*slack w.A i) 1 ≤ precision*slack w.A i := by
  refine (w.end_error i (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left ?_ precision_pos.le)
  rw [Real.sqrt_le_iff,sq]
  exact ⟨(w.sp i).le,mul_le_mul_of_nonneg_right (w.sub i) (w.sp i).le⟩

end RotaPacking.Design.Scene
