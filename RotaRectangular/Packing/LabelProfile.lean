module

public import RotaRectangular.Packing.RareProfile

/-! The overlap of two hole rows has the product-density bound.
This cancels the reference density in the threshold for a single
earlier label. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design

namespace Size

variable {n : ℕ} (s : Size n)
include s

theorem p_w (i : Fin n) : s.w ≤ s.p i :=
  (le_mul_of_one_le_left s.wp.le (by linarith [K_large] : 1 ≤ K)).trans (s.p_low _)

theorem p_product (o i : Fin n) : s.z ≤ n*(s.p o*s.p i) := by
  have w := s.wp
  have p := s.p_pos o
  rw [← div_le_iff₀' s.np,← s.ws,sq]
  exact mul_le_mul (s.p_w o) (s.p_w i) w.le p.le

theorem label_bound (i : Fin n) : 320000*s.k*s.p i ≤ 1/s.x^20 := by
  have xp := s.xp
  have e : 320000 ≤ s.x^8 := by linarith [s.large,s.xpow (j:=8) (by decide)]
  calc
    _ ≤ s.x^8*s.x^2*(1/s.x^30) :=
      mul_le_mul (mul_le_mul e s.k_bound (by positivity) (by positivity))
        (s.p_high i) (s.p_pos _).le (by positivity)
    _ = _ := by field_simp

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s) {i o : Fin n} {y : ℝ}

theorem label_pos (i : Fin n) : 0 < w.label i := by linarith [w.enough i]

theorem card_holes (i : Fin n) : ((holesAt w.A i).card:ℝ) ≤ n := by
  exact_mod_cast (card_le_univ (holesAt w.A i)).trans (by simpa using s.m_small)

theorem pair_rows (ne : i ≠ o) :
    ((holesAt w.A o ∩ holesAt w.A i).card:ℝ) ≤ 10*(n*(s.p o*s.p i)) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr s.m_small
  linarith [w.shape.pairs o i ne.symm,s.p_product o i,
    mul_le_mul_of_nonneg_right h (mul_pos (s.p_pos o) (s.p_pos i)).le]

theorem label_ratio (h : y ≤ 10*(n*(s.p o*s.p i))) :
    y/w.label o * (2*s.r/n) ≤ 1/s.x^20 := by
  have lp := w.label_pos o
  have rp := s.rp
  have np := s.np
  refine le_trans ?_ (s.label_bound i)
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos lp np)]
  have b := mul_le_mul_of_nonneg_right (w.size o).1 rp.le
  rw [← w.label_eq o] at b
  have t := mul_le_mul_of_nonneg_right b (mul_pos np (s.p_pos i)).le
  linarith [mul_le_mul_of_nonneg_right h rp.le]

theorem label_total (o i : Fin n) (nn : 0 ≤ y) (small : y ≤ n)
    (h : y ≤ 10*(n*(s.p o*s.p i))) :
    labelCost n (w.label o) s.r s.z y ≤ rare s.z := by
  have rp := s.rp
  have lp := w.label_pos o
  have k := s.tiny_power (by positivity) (w.label_ratio h)
  rw [mul_pow] at k
  have b : y/w.label o ≤ n := (div_le_self nn (by linarith [w.enough o])).trans small
  have a := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg nn lp.le) b 100)
    (Real.exp_pos (-(s.z^3)/2)).le).trans (s.cubic (by push_cast;linarith [s.big]))
  unfold labelCost
  linarith [s.five]

theorem common (o i : Fin n) (ne : i ≠ o) :
    labelCost n (w.label o) s.r s.z (holesAt w.A o ∩ holesAt w.A i).card ≤ rare s.z := by
  exact w.label_total o i (by positivity)
    ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (w.card_holes o)) (w.pair_rows ne)

end Scene
end RotaPacking.Design
