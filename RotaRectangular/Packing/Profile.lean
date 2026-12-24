module

public import RotaRectangular.Packing.SizeBounds

/-! The first half of the rows use a common hole probability to
create r expected early holes per column. Remaining rows use the
square-root profile for the actual scale at their time. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design.Size

variable {n : ℕ} (s : Size n) {i : Fin n}

def I (_s : Size n) := univ.filter (fun i : Fin n => i.val < n/2)
def root (t : ℕ) := Real.sqrt (s.z/s.b t)
def L (t : ℕ) := level n s.r t
def p (i : Fin n) := if i ∈ s.I then s.r/s.I.card else K*s.root i.val
def h (i : Fin n) := if i ∈ s.I then 0 else ⌈2000*(1+Real.log ((n:ℝ)/s.b i.val))⌉₊
def prelim : Scheme n := ⟨s.h,fun _ => 1,fun _ => by norm_num⟩

include s

theorem early_card : s.I.card = n/2 := by
  rw [I,Fin.card_filter_val_lt,min_eq_right (by omega)]

theorem early_size : (n:ℝ) ≤ 3*s.I.card ∧ (s.I.card:ℝ) ≤ n := by
  have a := s.n2
  rw [s.early_card]
  exact_mod_cast (show n ≤ 3 * (n/2) ∧ n/2 ≤ n by omega)

theorem early_pos : 0 < (s.I.card:ℝ) := by linarith [s.early_size.1,s.np]

theorem early_scale (hi : i ∈ s.I) : (n:ℝ) ≤ 2*s.b i.val := by
  have h : i.val < n/2 := (mem_filter.mp hi).2
  have y : 2*(i.val:ℝ) ≤ n := by exact_mod_cast (show 2*i.val ≤ n by omega)
  have t : (n:ℝ)-i.val ≤ s.b i.val := le_max_right ..
  linarith

theorem early_prob (hi : i ∈ s.I) : s.p i = s.r/s.I.card := ite_eq_left hi

theorem late_prob (hi : i ∉ s.I) : s.p i = K*s.root i.val := ite_eq_right hi

theorem early_skip (hi : i ∈ s.I) : s.h i = 0 := ite_eq_left hi

theorem L_one (t : ℕ) : 1 ≤ s.L t := level_one s.rp s.rank_le t

theorem L_pow (t : ℕ) : s.L t ^ 4 = (n:ℝ)/s.b t := level_pow s.rp n t

theorem root_pos (t : ℕ) : 0 < s.root t := Real.sqrt_pos_of_pos (div_pos s.zp (s.b_pos t))

theorem root_sq (t : ℕ) : s.root t ^ 2 = s.z/s.b t :=
  Real.sq_sqrt (div_pos s.zp (s.b_pos t)).le

theorem root_L (t : ℕ) : s.root t = s.w * s.L t ^ 2 := by
  have wp := s.wp
  have np := s.np
  unfold root
  rw [Real.sqrt_eq_iff_eq_sq (div_pos s.zp (s.b_pos t)).le (by positivity),
    mul_pow,s.ws,← pow_mul]
  rw [show 2 * 2 = 4 by decide,s.L_pow]
  field_simp

theorem root_low (t : ℕ) : s.w ≤ s.root t :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_left s.zp.le (s.b_pos t) (s.b_le t))

theorem root_early (hi : i ∈ s.I) : s.root i.val ≤ 2*s.w := by
  have wp := s.wp
  apply le_of_sq_le_sq _ (by positivity)
  rw [s.root_sq,mul_pow,s.ws,← mul_div_assoc,div_le_div_iff₀ (s.b_pos i.val) s.np]
  have h := mul_le_mul_of_nonneg_left (s.early_scale hi) s.zp.le
  linarith [mul_pos s.zp (s.b_pos i.val)]

theorem root_high (t : ℕ) : s.root t ≤ 1/s.x^31 := by
  have xp := s.xp
  apply le_of_sq_le_sq _ (by positivity)
  rw [s.root_sq,div_pow,one_pow,div_le_div_iff₀ (s.b_pos t) (by positivity),one_mul,← pow_mul]
  calc
    _ ≤ s.x*s.x^(31*2) := by gcongr; exact s.compare
    _ ≤ s.x^64 := by rw [← pow_succ']; exact s.pow (by decide)
    _ ≤ _ := s.rank_low.trans (s.b_rank _)

theorem early_high (hi : i ∈ s.I) : s.p i ≤ 3*s.r/n := by
  rw [s.early_prob hi,div_le_div_iff₀ s.early_pos s.np]
  linarith [mul_le_mul_of_nonneg_left s.early_size.1 s.rp.le]

theorem early_low (hi : i ∈ s.I) : a*s.w ≤ s.p i := by
  rw [s.early_prob hi]
  have h : a*s.w = s.r/n := (eq_div_iff s.np.ne').mpr s.rw_eq.symm
  rw [h]
  exact div_le_div_of_nonneg_left s.rp.le s.early_pos s.early_size.2

theorem p_root (i : Fin n) : K*s.root i.val ≤ s.p i := by
  by_cases hi : i ∈ s.I
  · have h : 2*K ≤ a := by unfold a; linarith [K_pos]
    refine le_trans (mul_le_mul_of_nonneg_left (s.root_early hi) K_pos.le) ?_
    exact (by linarith [mul_le_mul_of_nonneg_right h s.wp.le] : K*(2*s.w) ≤ a*s.w).trans
      (s.early_low hi)
  · exact (s.late_prob hi).ge

theorem p_low (i : Fin n) : K*s.w ≤ s.p i :=
  (mul_le_mul_of_nonneg_left (s.root_low _) K_pos.le).trans (s.p_root i)

theorem p_pos (i : Fin n) : 0 < s.p i := (mul_pos K_pos s.wp).trans_le (s.p_low i)

theorem p_high (i : Fin n) : s.p i ≤ 1/s.x^30 := by
  have xp := s.xp
  by_cases hi : i ∈ s.I
  · refine (s.early_high hi).trans ?_
    rw [s.order,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ s.x*s.x^66*s.x^30 := by
        have rp := s.rp
        gcongr
        · linarith [s.big,s.compare]
        · exact s.rank_high
      _ = s.x^97 := by ring
      _ ≤ _ := s.pow (by decide)
  · rw [s.late_prob hi]
    calc
      _ ≤ s.x * (1/s.x^31) := by
        have := s.root_pos i.val
        gcongr
        · exact s.Kx
        · exact s.root_high _
      _ = _ := by field_simp

theorem prob (i : Fin n) : 0 ≤ s.p i ∧ s.p i ≤ 1 :=
  ⟨(s.p_pos i).le,(s.p_high i).trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ s.x1) |>.trans (by norm_num))⟩

end RotaPacking.Design.Size
