module

public import RotaRectangular.Packing.LocalProfile

/-! At every row the product of density and terminal rank pays for
the logarithmic drawing budget. The product with the current rank
scale is larger still and pays for the initial dummy concentration. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design

namespace Size

variable {n : ℕ} (s : Size n)
include s

theorem wr : s.w*s.r = a*s.z := by
  have np := s.np
  rw [s.rw_eq,show s.w*(a*s.w*n) = a*(s.w^2*n) by ring,s.ws]
  field_simp

theorem root_rank (t : ℕ) : s.root t*s.r = a*s.z*s.L t^2 := by
  rw [s.root_L,← s.wr]
  ring

theorem root_scale (t : ℕ) : 100*s.z^2 ≤ s.root t * s.b t := by
  have xp := s.xp
  have rp := s.root_pos t
  apply le_of_mul_le_mul_left _ rp
  rw [← mul_assoc (s.root t) (s.root t),← sq (s.root t),s.root_product]
  have e : 100*s.z ≤ s.x^31 := by
    simpa using s.coefficient_bound (j:=31) (d:=1) (c:=100) (by norm_num) (by decide)
  have h := (s.root_high t).trans (one_div_le_one_div_of_le
    (by linarith [s.zp] : 0 < 100*s.z) e)
  have c := (le_div_iff₀ (by linarith [s.zp] : 0 < 100*s.z)).mp h
  linarith [mul_le_mul_of_nonneg_right c s.zp.le]

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s)

theorem strong (i : Fin n) :
    K^2/4*s.z*s.L i.val^2 ≤ Main.density w.A i*s.r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (w.low i) s.rp.le)
  rw [mul_assoc (K/4),s.root_rank]
  have kp := K_pos
  have zp := s.zp
  have h : K^2/4 ≤ K/4*a := by linarith [mul_le_mul_of_nonneg_left K_le_a kp.le]
  rw [← mul_assoc (K/4),← mul_assoc (K/4)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h zp.le) (sq_nonneg _)

theorem dense (i : Fin n) : K^2/4*s.z ≤ Main.density w.A i*s.r :=
  (le_mul_of_one_le_right (mul_nonneg (by positivity) s.zp.le)
    (one_le_pow₀ (s.L_one i.val))).trans (w.strong i)

theorem ample (i : Fin n) :
    1000000000000*s.z*s.L i.val^2 ≤ slack w.A i*s.r := by
  have h : 1000000000000 ≤ K^2/4 := by nlinarith [K_large]
  refine le_trans ?_ ((w.strong i).trans (mul_le_mul_of_nonneg_right (w.sub i) s.rp.le))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h s.zp.le) (sq_nonneg _)

theorem many (i : Fin n) : 1000000000000*s.z ≤ Main.density w.A i*s.r := by
  have h : 1000000000000 ≤ K^2/4 := by nlinarith [K_large]
  exact (mul_le_mul_of_nonneg_right h s.zp.le).trans (w.dense i)

theorem enough (i : Fin n) : 100 ≤ w.label i := by
  have kp : 0 < (s.k:ℝ) := by linarith [s.k_low,s.big]
  rw [label,le_div_iff₀ (by positivity)]
  linarith [s.k_high,w.many i,s.big]

theorem label_eq (i : Fin n) : 4000*s.k*w.label i = Main.density w.A i*s.r := by
  have kp : 0 < (s.k:ℝ) := by linarith [s.k_low,s.big]
  unfold label
  field_simp

theorem left_size (i : Fin n) : (s.k:ℝ) ≤ slack w.A i*s.r/2000 := by
  linarith [s.k_high,w.many i,s.big,mul_le_mul_of_nonneg_right (w.sub i) s.rp.le]

theorem slack_rank (i : Fin n) : 1 ≤ slack w.A i*s.r := by
  linarith [w.left_size i,s.k_low,s.big]

theorem current (i : Fin n) :
    2000000*s.z^2 ≤ precision^2*slack w.A i*s.b i.val := by
  have h : 20000000000000000 ≤ K/4 := by linarith [K_large]
  have t := (mul_le_mul_of_nonneg_right h (s.root_pos i.val).le).trans
    ((w.low i).trans (w.sub i))
  unfold precision
  linarith [mul_le_mul_of_nonneg_right t (s.b_pos i.val).le,s.root_scale i.val]

theorem sqrt_min (i : Fin n) :
    s.z/s.r ≤ Main.density w.A i := by
  rw [div_le_iff₀ s.rp]
  linarith [w.many i,s.big]

end Scene
end RotaPacking.Design
