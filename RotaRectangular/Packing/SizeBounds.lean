module

public import RotaRectangular.Packing.Size

/-! Bounds on the main length, terminal rank and marking probability. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main

namespace RotaPacking.Design.Size

variable {n : ℕ} (s : Size n)
include s

theorem xpow {j : ℕ} (p : 1 ≤ j) : s.x ≤ s.x^j := le_self_pow₀ s.x1 (by omega)

theorem rank_low : s.x^64 ≤ s.r := by
  have h : (s.x^64)^2 = (n:ℝ) := by rw [s.order,← pow_mul]
  have q := s.ratio
  rw [div_eq_iff s.np.ne'] at q
  apply le_of_sq_le_sq _ s.rp.le
  rw [h,q]
  exact le_mul_of_one_le_left s.np.le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a_one) s.z1)

theorem rank_high : s.r ≤ s.x^66 := by
  have xp := s.xp
  have ap : 0 < a := by linarith [a_one]
  have zp := s.zp
  have q := (div_eq_iff s.np.ne').mp s.ratio
  apply le_of_sq_le_sq _ (by positivity)
  rw [q,s.order]
  calc
    _ ≤ s.x^2*s.x*s.x^128 := by gcongr <;> first | exact s.enough | exact s.compare
    _ = s.x^131 := by ring
    _ ≤ _ := by rw [← pow_mul]; exact s.pow (by decide)

theorem rank_le : s.r ≤ n :=
  by rw [s.order];exact s.rank_high.trans (s.pow (by decide))

theorem rank_big : 2000 ≤ s.r := by linarith [s.large,s.xpow (j:=64) (by decide),s.rank_low]

theorem coefficient_bound {c : ℝ} {d j : ℕ} (h : c ≤ 10^50) (e : d+1 ≤ j) :
    c * s.z^d ≤ s.x^j := by
  have xp := s.xp
  have zp := s.zp
  calc
    _ ≤ s.x * s.x^d := by gcongr; exact h.trans s.large; exact s.compare
    _ = s.x^(d+1) := by rw [pow_succ']
    _ ≤ _ := s.pow e

theorem big_rank {c : ℝ} {d : ℕ} (h : c ≤ 10^50) (e : d ≤ 63) :
    c * s.z^d ≤ s.r :=
  (s.coefficient_bound h (j:=64) (by omega)).trans s.rank_low

theorem rlog {c : ℝ} (h : c ≤ 10^50) : c * s.z ≤ s.r := by
  simpa using s.big_rank (d:=1) h (by decide)

theorem u_high : s.u ≤ 1/s.x^61 := by
  have xp := s.xp
  have rp := s.rp
  rw [u,s.order,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ s.x * s.x^66 * s.x^61 := by gcongr; exact s.Fx; exact s.rank_high
    _ = _ := by ring

theorem u_tiny : s.u ≤ 1/100 := by
  have h : 100 ≤ s.x^61 := by linarith [s.xpow (j:=61) (by decide),s.big,s.compare]
  exact s.u_high.trans (one_div_le_one_div_of_le (by norm_num) h)

theorem rank_ratio : 2*s.r/n ≤ 1/s.x^61 := by
  refine le_trans ?_ s.u_high
  unfold u
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold F; norm_num) s.rp.le) s.np.le

theorem m_small : s.m ≤ n := Nat.sub_le _ _

theorem gap_raw : ((n:ℝ)-s.m) = ⌈4 * (a*F) * errorScale n⌉₊ := by
  have eq : 4*(a*F)*errorScale n = 4*F*s.r := by rw [s.r_def];ring
  have npos := s.np
  have le : 4*F*s.r ≤ (n:ℝ) := by
    have t := (div_le_iff₀ s.np).mp s.u_tiny
    linarith
  have ok : ⌈4 * (a*F) * errorScale n⌉₊ ≤ n := Nat.ceil_le.mpr (eq.le.trans le)
  rw [s.m_def,width,Nat.cast_sub ok]
  ring

theorem gap : 4*F*s.r ≤ ((n:ℝ)-s.m) ∧ ((n:ℝ)-s.m) ≤ 5*F*s.r := by
  have eq : 4*(a*F)*errorScale n = 4*F*s.r := by rw [s.r_def];ring
  have h := one_le_mul_of_one_le_of_one_le F_one (by linarith [s.rank_big] : 1 ≤ s.r)
  rw [s.gap_raw,eq]
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*F*s.r by linarith)]⟩

theorem gap_ratio : 4*s.u ≤ ((n:ℝ)-s.m)/n ∧ ((n:ℝ)-s.m)/n ≤ 5*s.u := by
  unfold u
  rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc,← mul_assoc]
  exact ⟨div_le_div_of_nonneg_right s.gap.1 s.np.le,
    div_le_div_of_nonneg_right s.gap.2 s.np.le⟩

theorem m_lt : s.m < n := by
  have : 0 < F*s.r := mul_pos (by linarith [F_one]) s.rp
  exact_mod_cast (show (s.m:ℝ) < n by linarith [s.gap.1])

theorem m_large : (n:ℝ)/2 ≤ s.m := by
  have h := (div_le_iff₀ s.np).mp (s.gap_ratio.2.trans (show 5*s.u ≤ 1/2 by linarith [s.u_tiny]))
  linarith

theorem b_rank (t : ℕ) : s.r ≤ s.b t := le_max_left ..
theorem b_pos (t : ℕ) : 0 < s.b t := s.rp.trans_le (s.b_rank t)
theorem b_le (t : ℕ) : s.b t ≤ n := scale_le s.rank_le t
theorem b_end : s.b n = s.r := scale_end s.rp.le _
theorem b_large (t : ℕ) : s.z^3 ≤ s.b t := by
  simpa using (s.big_rank (c:=1) (d:=3) (by norm_num) (by decide)).trans (s.b_rank t)

theorem many : 100 ≤ s.k := by
  exact_mod_cast (show (100:ℝ) ≤ s.k by unfold k;linarith [s.big,Nat.le_ceil (20*s.z)])
theorem k_low : 20*s.z ≤ s.k := Nat.le_ceil _
theorem k_high : (s.k:ℝ) ≤ 21*s.z := by
  unfold k
  linarith [s.big,Nat.ceil_lt_add_one (by linarith [s.big] : 0 ≤ 20*s.z)]
theorem k_bound : (s.k:ℝ) ≤ s.x^2 := by
  refine s.k_high.trans ?_
  simpa using s.coefficient_bound (c:=21) (d:=1) (j:=2) (by norm_num) (by decide)
theorem l_low : 1000000*s.z ≤ s.l := Nat.le_ceil _
theorem l_high : (s.l:ℝ) ≤ switchCap*s.z := by
  unfold l switchCap
  linarith [s.big,Nat.ceil_lt_add_one (by linarith [s.big] : 0 ≤ 1000000*s.z)]
theorem kl : s.k ≤ s.l := by
  exact_mod_cast (show (s.k:ℝ) ≤ s.l by linarith [s.k_high,s.l_low,s.big])
theorem depth : cutOrder s.z ≤ s.l := by
  have h := Nat.ceil_lt_add_one (by linarith [s.big] : 0 ≤ 200*s.z)
  have w : ((cutOrder s.z):ℝ) ≤ s.l := by
    unfold cutOrder
    push_cast
    linarith [s.l_low,s.big]
  exact_mod_cast w

end RotaPacking.Design.Size
