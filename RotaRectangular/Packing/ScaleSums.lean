module

public import RotaRectangular.Packing.PatternGeometry

/-! Two sums for the scale profile. The reciprocal square sum
controls the stopped martingales. The fourth root telescope bounds
the mean proposal budget. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Design

variable {n t T : ℕ} {r x y : ℝ}

theorem scale_pos (rp : 0 < r) (n t : ℕ) : 0 < scale n r t :=
  rp.trans_le (le_max_left ..)

theorem scale_le (rn : r ≤ n) (t : ℕ) : scale n r t ≤ n :=
  max_le rn (sub_le_self _ (by positivity))

theorem scale_anti (n : ℕ) (r : ℝ) (le : t ≤ T) : scale n r T ≤ scale n r t :=
  max_le_max le_rfl (sub_le_sub_left (Nat.cast_le.mpr le) _)

theorem scale_end (rp : 0 ≤ r) (n : ℕ) : scale n r n = r := by
  simp [scale,rp]

theorem decay_step (rp : 0 < r) (ht : t < n) :
    (4/scale n r t)^2 ≤ 64/(r+(n-t.succ:ℝ)) - 64/(r+(n-t:ℝ)) := by
  have a := scale_pos rp n t
  have b : 0 < r + (n-t.succ:ℝ) := by
    have h : (t.succ:ℝ) ≤ n := by exact_mod_cast ht
    linarith
  have c : 0 < r + (n-t:ℝ) := by push_cast at b; linarith
  have ub : r + (n-t:ℝ) ≤ 2 * scale n r t := by
    unfold scale
    linarith [le_max_left r ((n:ℝ)-t), le_max_right r ((n:ℝ)-t)]
  have ab : r + (n-t.succ:ℝ) ≤ 2 * scale n r t := by push_cast; linarith
  have w := mul_le_mul ab ub c.le (by positivity)
  field_simp
  push_cast at *
  nlinarith

theorem decay (rp : 0 < r) (stop : T ≤ n) :
    ∑ t ∈ range T, (4/scale n r t)^2 ≤ 64/scale n r T := by
  refine (sum_le_sum (s:=range T)
    (fun t ht => decay_step rp ((mem_range.mp ht).trans_le stop))).trans ?_
  rw [sum_range_sub (fun t : ℕ => 64/(r + (n-t:ℝ)))]
  refine (sub_le_self _ (by simp; positivity)).trans ?_
  have l : (T:ℝ) ≤ n := Nat.cast_le.mpr stop
  exact div_le_div_of_nonneg_left (by norm_num) (scale_pos rp _ _)
    (max_le (by linarith) (by linarith))

def fourth (x : ℝ) := Real.sqrt (Real.sqrt x)

theorem fourth_pos (xp : 0 < x) : 0 < fourth x :=
  Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos xp)

theorem fourth_mono (h : x ≤ y) : fourth x ≤ fourth y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem fourth_pow (xp : 0 ≤ x) : fourth x ^ 4 = x := by
  unfold fourth
  rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt xp]

theorem fourth_step (h : 1 ≤ x) :
    1 ≤ 4 * (fourth x - fourth (x-1)) * fourth x ^ 3 := by
  have a : 0 ≤ fourth x := (fourth_pos (by linarith : 0 < x)).le
  have b : 0 ≤ fourth (x-1) := Real.sqrt_nonneg _
  have c : fourth (x-1) ≤ fourth x := fourth_mono (by linarith)
  calc
    1 = (fourth x - fourth (x-1)) * (fourth x + fourth (x-1)) *
        (fourth x ^ 2 + fourth (x-1)^2) := by
      rw [show (fourth x - fourth (x-1)) * (fourth x + fourth (x-1)) *
        (fourth x ^ 2 + fourth (x-1)^2) = fourth x^4 - fourth (x-1)^4 by ring,
        fourth_pow (by linarith),fourth_pow (by linarith)]
      ring
    _ ≤ (fourth x - fourth (x-1)) * (2*fourth x) * (2*fourth x ^2) := by
      have := sub_nonneg.mpr c
      gcongr
      · linarith
      · nlinarith
    _ = _ := by ring

def level (n : ℕ) (r : ℝ) (t : ℕ) := fourth n / fourth (scale n r t)

theorem level_one (rp : 0 < r) (rn : r ≤ n) (t : ℕ) : 1 ≤ level n r t :=
  (one_le_div (fourth_pos (scale_pos rp n t))).mpr (fourth_mono (scale_le rn t))

theorem level_pow (rp : 0 < r) (n t : ℕ) : level n r t ^ 4 = (n:ℝ)/scale n r t := by
  rw [level,div_pow,fourth_pow (by positivity),fourth_pow (scale_pos rp n t).le]

theorem level_step (rp : 0 < r) (ht : t < n) :
    level n r t ^ 3 ≤ 4 * fourth n ^ 3 *
      (fourth ((n:ℝ)-t) - fourth ((n:ℝ)-t.succ)) := by
  have h : 1 ≤ (n:ℝ)-t := by
    have : (t.succ:ℝ) ≤ n := by exact_mod_cast ht
    push_cast at this; linarith
  have m : fourth ((n:ℝ)-t) ≤ fourth (scale n r t) := fourth_mono (le_max_right ..)
  have a : 0 ≤ fourth n := Real.sqrt_nonneg _
  have b : 0 ≤ fourth ((n:ℝ)-t) := Real.sqrt_nonneg _
  have c : 0 ≤ fourth ((n:ℝ)-t) - fourth ((n:ℝ)-t.succ) :=
    sub_nonneg.mpr (fourth_mono (by push_cast; linarith))
  have s := fourth_step h
  rw [show (n:ℝ)-t-1 = (n:ℝ)-t.succ by push_cast;ring] at s
  have q := s.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b m 3) (by positivity))
  rw [level,div_pow,div_le_iff₀ (pow_pos (fourth_pos (scale_pos rp n t)) 3)]
  linarith [mul_le_mul_of_nonneg_left q (pow_nonneg a 3)]

theorem level_sum (rp : 0 < r) (n : ℕ) :
    ∑ i : Fin n, level n r i.val ^ 3 ≤ 4 * (n:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => level n r t ^ 3)]
  refine (sum_le_sum (s:=range n) (fun t ht => level_step rp (mem_range.mp ht))).trans ?_
  rw [← mul_sum,sum_range_sub' (fun t : ℕ => fourth ((n:ℝ)-t))]
  simp only [Nat.cast_zero,sub_zero,sub_self,show fourth 0 = 0 by simp [fourth]]
  rw [mul_assoc,← pow_succ,fourth_pow (by positivity)]

end RotaPacking.Design
