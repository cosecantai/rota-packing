module

public import RotaRectangular.Packing.MarkProfile

/-! Common arithmetic for the simultaneous rare events. The cubic
exponential error absorbs every factor n^j with j ≤ 210 log n. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design.Size

variable {n : ℕ} (s : Size n)

def reserve := Real.exp (-10*s.z)

include s

theorem reserve_pos : 0 < s.reserve := Real.exp_pos _

theorem reserve_eq : (n:ℝ)^2*s.reserve = rare s.z := by
  rw [s.nz,reserve,← Real.exp_nat_mul,← Real.exp_add,rare]
  push_cast
  congr 1
  ring

theorem reserve_bound {u : ℝ} (hu : u ≤ (n:ℝ)^2) : u*s.reserve ≤ rare s.z :=
  (mul_le_mul_of_nonneg_right hu s.reserve_pos.le).trans_eq s.reserve_eq

theorem n_large : 100000 ≤ (n:ℝ) := s.big.trans (s.compare.trans s.xn)

theorem five : 5*s.reserve ≤ rare s.z :=
  s.reserve_bound (by nlinarith [s.n_large])

theorem power {u : ℝ} (nn : 0 ≤ u) (h : u ≤ 1/3) : u^s.k ≤ s.reserve := by
  have t : 1/3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
  refine (pow_le_pow_left₀ nn (h.trans t) s.k).trans ?_
  rw [← Real.exp_nat_mul,reserve,Real.exp_le_exp]
  linarith [s.k_low,s.big]

theorem inverse {d : ℕ} (h : 1280 ≤ d) : 1/s.x^d ≤ s.reserve := by
  refine (one_div_le_one_div_of_le (pow_pos s.xp 1280) (s.pow h)).trans ?_
  rw [s.exp,← Real.exp_nat_mul,one_div,← Real.exp_neg,reserve,Real.exp_le_exp]
  push_cast
  linarith

theorem tiny_power {u : ℝ} (nn : 0 ≤ u) (h : u ≤ 1/s.x^20) : u^100 ≤ s.reserve := by
  refine (pow_le_pow_left₀ nn h 100).trans ?_
  rw [div_pow,one_pow,← pow_mul]
  exact s.inverse (by decide)

theorem cubic {j : ℕ} (h : (j:ℝ) ≤ 210*s.z) :
    (n:ℝ)^j * Real.exp (-(s.z^3)/2) ≤ s.reserve := by
  rw [s.nz,← Real.exp_nat_mul,← Real.exp_add,reserve,Real.exp_le_exp]
  have a : 100000*s.z^2 ≤ s.z^3 := by
    linarith [mul_le_mul_of_nonneg_right s.big (sq_nonneg s.z)]
  linarith [mul_le_mul_of_nonneg_right h s.zp.le,mul_le_mul_of_nonneg_right s.z1 s.zp.le]

theorem cubic_small : Real.exp (-(s.z^3)/2) ≤ s.reserve := by
  simpa using s.cubic (j:=0) (by push_cast;linarith [s.big])

theorem left :
    2*(36000*s.B/s.r)^s.k + Real.exp (-(s.z^3)/2) ≤ rare s.z := by
  have h : 36000*s.B/s.r = 36000/10000000000 := by
    have := s.rp
    unfold B; field_simp
  rw [h]
  linarith [s.power (u:=36000/10000000000) (by norm_num) (by norm_num),
    s.cubic_small,s.five,s.reserve_pos]

theorem right : rightCost n s.k s.B s.β s.z ≤ rare s.z := by
  have h : 4000*(s.B*s.β) = 4000*54/10000000000 := by
    have := s.rp
    unfold B β; field_simp
  rw [rightCost,h]
  linarith [s.power (u:=4000*54/10000000000) (by norm_num) (by norm_num),
    s.cubic (j:=s.k) (by linarith [s.k_high,s.big]),s.five]

end RotaPacking.Design.Size
