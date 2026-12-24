module

public import RotaRectangular.Packing.DensityError

/-! Initial and terminal inequalities for each late row and the
conditional one-cell proposal estimate. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late RotaPacking.Walk

namespace RotaPacking.Design

namespace Size

variable {n : ℕ} (s : Size n)
include s

theorem gap_tiny (t : ℕ) : Walk.gap switchCap s.z (s.b t) ≤ precision/100 := by
  unfold Walk.gap switchCap precision
  rw [div_le_iff₀ (s.b_pos t)]
  linarith [s.big_rank (d:=2) (c:=10^20) (by norm_num) (by decide),s.b_rank t,sq_nonneg s.z]

theorem weight_tiny (t : ℕ) : 10/s.b t ≤ precision/100 := by
  unfold precision
  rw [div_le_iff₀ (s.b_pos t)]
  linarith [s.large,s.xpow (j:=64) (by decide),s.rank_low,s.b_rank t]

theorem exp_eighth : Real.exp (-s.z/8) = 1/s.x^16 := by
  rw [s.exp,← Real.exp_nat_mul,one_div,← Real.exp_neg]
  push_cast
  congr 1
  ring

theorem switch_length : (switchDepth s.z:ℝ)+2 ≤ 34*s.z := by
  have h := (depth_bounds s.z1).2.2
  push_cast at h
  linarith [s.z1]

theorem schedule (i : Fin n) : s.k + s.h i ≤ s.l := by
  have h : (s.k:ℝ)+s.h i ≤ s.l := by
    linarith [s.l_low,s.k_high,s.h_large i,s.z1]
  exact_mod_cast h

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s) {i : Fin n}

theorem initial (i : Fin n) : Initial (s.b i.val) s.z (slack w.A i) :=
  ⟨by linarith [s.big],s.b_pos _,w.sp i,s.gap_tiny _,s.weight_tiny _,w.current i⟩

theorem load_precise (i : Fin n) :
    Main.deviation c0 s.z (s.b i.val) 1 ≤ precision * slack w.A i := by
  have h : 2*tolerance c0 ≤ precision*(K/4) := by unfold precision K; linarith [tol_pos]
  linarith [mul_le_mul_of_nonneg_right h (s.root_pos i.val).le,
    mul_le_mul_of_nonneg_left ((w.low i).trans (w.sub i)) precision_pos.le,
    s.deviation_bound i.val]

theorem lateStep (ρ : Ranks n s.m) (hi : i ∉ s.I) : LateStep (w.run ρ) s.q i :=
  ⟨s.q_late hi,w.initial i,w.load_precise i⟩

theorem slack_sparse (i : Fin n) : 2*slack w.A i ≤ Real.exp (-s.z/8) := by
  rw [s.exp_eighth]
  have xp := s.xp
  refine (mul_le_mul_of_nonneg_left (w.slack_small i) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 2 ≤ s.x^12 := by linarith [s.xpow (j:=12) (by decide),s.big,s.compare]
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg xp.le 16)]

theorem restricted (ρ : Ranks n s.m) (hi : i ∉ s.I) : Restricted (w.run ρ) s.q i := by
  refine ⟨w.lateStep ρ hi,w.slack_sparse i,?_,?_,w.start_sqrt i,?_⟩
  · change error s.z c0 (s.b n) _ _ ≤ _
    rw [s.b_end]
    exact w.end_left i
  · change Main.deviation c0 s.z (s.b n) _ ≤ _
    rw [s.b_end]
    exact w.deviation_end i
  · change error s.z c0 (s.b n) _ _ ≤ _
    rw [s.b_end]
    exact w.end_error i (Real.sqrt_nonneg _) (by rw [Real.sqrt_le_iff];norm_num)

theorem short (i : Fin n) :
    (s.h i:ℝ)*((switchDepth s.z:ℝ)+2) ≤ slack w.A i*s.r/3 := by
  have L := s.L_one i.val
  have zp := s.zp
  calc
    _ ≤ 10000*s.L i.val*(34*s.z) := by
      gcongr
      · exact s.h_level _
      · exact s.switch_length
    _ ≤ _ := by
      have h : s.L i.val ≤ s.L i.val^2 := le_self_pow₀ L (by decide)
      linarith [mul_le_mul_of_nonneg_left h zp.le,
        mul_nonneg zp.le (sq_nonneg (s.L i.val)),w.ample i]

theorem cell (ρ : Ranks n s.m) (i : Fin n) (hi : 0 < w.d.h i) :
    CellScale (w.run ρ) s.q w.d s.k s.β i := by
  have late : i ∉ s.I := fun he => hi.ne' (s.early_skip he)
  refine ⟨w.lateStep ρ late,w.short i,s.schedule i,?_⟩
  change 9*(2*slack w.A i)/(slack w.A i*s.r/3) ≤ 54/s.r
  have sp := w.sp i
  have rp := s.rp
  field_simp
  norm_num

end Scene
end RotaPacking.Design
