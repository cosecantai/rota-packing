module

public import RotaRectangular.Packing.LateProfile

/-! For every late row, compare the number of available slots to
the fixed gap in the width. Its logarithm is covered by the chosen
row-dependent number of proposals. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design

namespace Size

variable {n : ℕ} (s : Size n)
include s

theorem gap_pos : 0 < ((n:ℝ)-s.m) := sub_pos.mpr (Nat.cast_lt.mpr s.m_lt)

theorem gap_k : s.k ≤ n-s.m := by
  have h : 1 ≤ 4*F := by linarith [F_one]
  have t := (le_mul_of_one_le_left s.rp.le h).trans s.gap.1
  have u : (s.k:ℝ) ≤ ((n-s.m:ℕ):ℝ) := by
    rw [Nat.cast_sub s.m_small]
    exact s.k_high.trans ((s.rlog (by norm_num)).trans t)
  exact_mod_cast u

theorem gap_large : 2*K*s.w ≤ ((n:ℝ)-s.m)/n := by
  refine le_trans ?_ s.gap_ratio.1
  rw [s.u_def]
  have h : K ≤ F*a := K_le_a.trans (le_mul_of_one_le_left (by linarith [a_one]) F_one)
  linarith [mul_le_mul_of_nonneg_right h s.wp.le,mul_pos K_pos s.wp]

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s) {i : Fin n}

theorem ratio_holes (hi : i ∉ s.I) :
    ((holesAt w.A i).card:ℝ) ≤ ((n:ℝ)-s.m) * s.L i.val^2 := by
  have high := (w.size i).2
  rw [s.late_prob hi,s.root_L] at high
  have v : Main.density w.A i ≤ ((n:ℝ)-s.m)/n * s.L i.val^2 :=
    by linarith [mul_le_mul_of_nonneg_right s.gap_large (sq_nonneg (s.L i.val))]
  unfold Main.density fraction at v
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right s.np] at v
  exact v

theorem ratio_slots (hi : i ∉ s.I) :
    (slots w.A i:ℝ) / ((slots w.A i:ℝ)-(holesAt w.A i).card) ≤ 2*((n:ℝ)/s.b i.val) := by
  rw [width_gap w.A s.m_small,Nat.cast_add,Nat.cast_sub s.m_small,add_sub_cancel_right,
    ← s.L_pow,div_le_iff₀ s.gap_pos]
  have h := s.L_one i.val
  have q : 1+s.L i.val^2 ≤ 2*s.L i.val^4 := by
    linarith [pow_le_pow_right₀ h (show 2 ≤ 4 by decide),one_le_pow₀ (n:=4) h]
  linarith [w.ratio_holes hi,mul_le_mul_of_nonneg_right q s.gap_pos.le]

theorem high (hi : i ∉ s.I) :
    100*(1+Real.log ((slots w.A i:ℝ)/((slots w.A i:ℝ)-(holesAt w.A i).card))) ≤ s.h i := by
  have h : 0 < (slots w.A i:ℝ)/((slots w.A i:ℝ)-(holesAt w.A i).card) := by
    rw [width_gap w.A s.m_small,Nat.cast_add,Nat.cast_sub s.m_small,add_sub_cancel_right]
    exact div_pos (add_pos_of_pos_of_nonneg s.gap_pos (by positivity)) s.gap_pos
  have t := Real.log_le_log h (w.ratio_slots hi)
  rw [Real.log_mul (by norm_num) (div_pos s.np (s.b_pos i.val)).ne'] at t
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),s.log_nn i.val,(s.h_bound hi).1]

theorem hallScale (hi : i ∉ s.I) : HallScale w.A w.d s.r s.k i := by
  refine ⟨w.slack_rank i,rfl,?_,?_,s.h_many hi,w.high hi⟩
  · rw [width_gap w.A s.m_small]
    exact Nat.add_le_add_right s.gap_k _
  · change (s.h i:ℝ) ≤ slack w.A i*s.r/20
    linarith [s.h_large i,w.many i,s.big,mul_le_mul_of_nonneg_right (w.sub i) s.rp.le]

end Scene
end RotaPacking.Design
