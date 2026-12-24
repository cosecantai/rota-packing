module

public import RotaRectangular.Packing.Profile

/-! The logarithmic proposal cap has bounded mean against the
square-root hole profile, by the fourth-root sum. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design.Size

variable {n : ℕ} (s : Size n) {i : Fin n}
include s

theorem log_nn (t : ℕ) : 0 ≤ Real.log ((n:ℝ)/s.b t) :=
  Real.log_nonneg ((one_le_div (s.b_pos t)).mpr (s.b_le _))

theorem log_high (t : ℕ) : Real.log ((n:ℝ)/s.b t) ≤ s.z := by
  rw [s.log]
  have h : 1 ≤ s.b t := by linarith [s.rank_big,s.b_rank t]
  exact Real.log_le_log (div_pos s.np (s.b_pos _)) (div_le_self s.np.le h)

theorem log_L (t : ℕ) : Real.log ((n:ℝ)/s.b t) ≤ 4*(s.L t-1) := by
  rw [← s.L_pow,Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (show 0 < s.L t by linarith [s.L_one t])]

theorem h_bound (hi : i ∉ s.I) :
    2000*(1+Real.log ((n:ℝ)/s.b i.val)) ≤ s.h i ∧
    (s.h i:ℝ) ≤ 2000*(1+Real.log ((n:ℝ)/s.b i.val))+1 := by
  rw [h,ite_eq_right hi]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith [s.log_nn i.val])).le⟩

theorem h_many (hi : i ∉ s.I) : 1000 ≤ s.h i := by
  exact_mod_cast (show (1000:ℝ) ≤ s.h i by linarith [(s.h_bound hi).1,s.log_nn i.val])

theorem h_pos (hi : i ∉ s.I) : 0 < s.h i := lt_of_lt_of_le (by decide) (s.h_many hi)

theorem h_large (i : Fin n) : (s.h i:ℝ) ≤ 5000*s.z := by
  by_cases hi : i ∈ s.I
  · rw [s.early_skip hi,Nat.cast_zero]; linarith [s.big]
  · linarith [(s.h_bound hi).2,s.log_high i.val,s.big]

theorem h_level (i : Fin n) : (s.h i:ℝ) ≤ 10000*s.L i.val := by
  by_cases hi : i ∈ s.I
  · rw [s.early_skip hi,Nat.cast_zero]; linarith [s.L_one i.val]
  · linarith [(s.h_bound hi).2,s.log_L i.val,s.L_one i.val]

theorem proposal_price (i : Fin n) :
    s.p i*s.h i ≤ 10000*K*s.w*s.L i.val^3 := by
  have kp := K_pos
  have wp := s.wp
  have lp : 0 < s.L i.val := by linarith [s.L_one i.val]
  by_cases hi : i ∈ s.I
  · rw [s.early_skip hi,Nat.cast_zero,mul_zero]; positivity
  · rw [s.late_prob hi,s.root_L]
    calc
      _ ≤ K*(s.w*s.L i.val^2)*(10000*s.L i.val) := by gcongr;exact s.h_level _
      _ = _ := by ring

theorem proposal_total :
    ∑ i, s.p i*s.h i ≤ 40000*K*s.w*n := by
  refine (sum_le_sum (s:=univ) fun i _ => s.proposal_price i).trans ?_
  rw [← mul_sum]
  have kp := K_pos
  have wp := s.wp
  calc
    _ ≤ 10000*K*s.w*(4*n) :=
      mul_le_mul_of_nonneg_left (level_sum s.rp n) (by positivity)
    _ = _ := by ring

theorem cheap :
    2*(∑ i, s.p i*s.h i) + 8*s.z*(5000*s.z) ≤ s.B := by
  have h : 40000*K*s.w*n = 40000/1000000000000000000*s.r := by
    rw [s.rw_eq,a]
    ring
  have t := s.big_rank (c:=10000000000000000) (d:=2) (by norm_num) (by decide)
  unfold B
  linarith [s.proposal_total,s.rp]

theorem row_mean (i : Fin n) : 160*s.z ≤ s.m*s.p i := by
  have h : s.z ≤ s.w*n := by
    rw [s.wn,errorScale,← s.log]
    exact Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_right (s.compare.trans s.xn) s.zp.le])
  have kp := K_pos
  have wp := s.wp
  have np := s.np
  calc
    _ ≤ (n:ℝ)/2*(320*s.w) := by linarith
    _ ≤ (s.m:ℝ)*s.p i := by
      refine mul_le_mul s.m_large ?_ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right (by linarith [K_large] : 320 ≤ K) wp.le).trans
        (s.p_low i)

theorem early_mean : mass s.p s.I = s.r := by
  unfold mass
  rw [sum_congr rfl (fun i hi => s.early_prob hi),sum_const,nsmul_eq_mul]
  have := s.early_pos
  field_simp

theorem early_second : mass (fun i => s.p i ^ 2) s.I ≤ 3*(a^2*s.z) := by
  rw [← s.ratio]
  unfold mass
  calc
    _ ≤ ∑ i ∈ s.I, s.p i*(3*s.r/n) := by
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (s.early_high hi) (s.p_pos i).le
    _ = _ := by rw [← sum_mul,← mass,s.early_mean]; ring

theorem means : Means s.m s.p s.I s.prelim s.z s.r (5000*s.z) s.B :=
  ⟨by linarith [s.big],s.nz.le,s.m_small,s.prob,s.row_mean,s.early_mean,
    s.rlog (by norm_num),by linarith [s.big],s.h_large,s.cheap⟩

theorem pattern : ∃ A : Pattern n s.m, Shape A s.p s.I s.prelim s.z s.r s.B :=
  s.means.shape

end RotaPacking.Design.Size
