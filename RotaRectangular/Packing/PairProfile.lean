module

public import RotaRectangular.Packing.RareProfile

/-! The bad-pair cost includes both the local survival probability
and the conditional marking bound. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design

namespace Size

variable {n : ℕ} (s : Size n)
include s

theorem base_high : a^2*s.z ≤ s.x^3 := by
  have ap : 0 < a := by linarith [a_one]
  have zp := s.zp
  rw [show s.x^3 = s.x^2*s.x by ring]
  gcongr
  · exact s.enough
  · exact s.compare

theorem base_cap : 1021*(a^2*s.z) ≤ s.x^4 := by
  have b := s.base_pos
  have xp := s.xp
  rw [show s.x^4 = s.x*s.x^3 by ring]
  exact mul_le_mul (by linarith [s.compare,s.big]) s.base_high b.le xp.le

theorem pair_cap : s.pair+s.k ≤ s.x^4 := by
  unfold pair
  linarith [s.base_cap,s.base_low,s.k_high]

theorem pair_eq : ((n:ℝ)/s.pair)*(2*s.r/n)^2 = 4/1000 := by
  have rp := s.rp
  have np := s.np
  rw [pair,← s.ratio]
  field_simp
  norm_num

theorem pair_main : ((n:ℝ)/s.pair)^s.k * (2*(2*s.r/n)^(2*s.k)) ≤ 2*s.reserve := by
  rw [pow_mul,mul_left_comm,← mul_pow,s.pair_eq]
  exact mul_le_mul_of_nonneg_left (s.power (by norm_num) (by norm_num)) (by norm_num)

theorem pair_marks {y : ℝ} (nn : 0 ≤ y) (hy : y ≤ s.x^4) :
    (y*(s.pair+s.k)*s.u)^100 ≤ s.reserve := by
  have xp := s.xp
  have up := s.up
  have pp := s.pair_pos
  apply s.tiny_power (by positivity)
  calc
    _ ≤ s.x^4*s.x^4*(1/s.x^61) :=
      mul_le_mul (mul_le_mul hy s.pair_cap (by positivity) (by positivity))
        s.u_high up.le (by positivity)
    _ = 1/s.x^53 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (s.pow (by decide))

theorem pair_total {y : ℝ} (nn : 0 ≤ y) (hy : y ≤ s.x^4) :
    pairCost n s.k s.pair s.r s.u s.z y ≤ rare s.z := by
  have le : y ≤ n := by rw [s.order];exact hy.trans (s.pow (by decide))
  have h := mul_le_mul_of_nonneg_left s.pair_main nn
  have a : 4*y+3 ≤ (n:ℝ)^2 := by nlinarith [s.n_large]
  unfold pairCost
  linarith [s.pair_marks nn hy,s.cubic_small,s.reserve_bound a]

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s)

theorem shared (j l : Fin s.m) (ne : j ≠ l) :
    pairCost n s.k s.pair s.r s.u s.z
      (early w.A s.I j ∩ early w.A s.I l).card ≤ rare s.z := by
  apply s.pair_total (by positivity)
  linarith [w.shape.shared j l ne,s.early_second,s.base_low,s.base_cap,s.base_pos]

end Scene
end RotaPacking.Design
