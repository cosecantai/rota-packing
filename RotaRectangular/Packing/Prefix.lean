module

public import RotaRectangular.Packing.Partners
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The extra weight of an ordered prefix of distinct draws from a
fixed live list, before the dummy partners have been revealed. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d l h : ℕ} {B J η w k a b : ℝ} {F D : Finset E} {τ : E → Y}
  {L S : Finset Y} {y : Y}

def chance (w a : ℝ) := (max w a)⁻¹

theorem chance_nonneg (hw : 0 < w) (a : ℝ) : 0 ≤ chance w a :=
  inv_nonneg.mpr (le_max_of_le_left hw.le)

theorem chance_bound (hw : 0 < w) (a : ℝ) : chance w a ≤ w⁻¹ :=
  one_div_le_one_div_of_le hw (le_max_left ..) |>.trans_eq (one_div _)
    |>.trans' (le_of_eq (one_div _).symm)

theorem chance_tilt (hw : 0 < w) (hk : 0 ≤ k) (near : b ≤ a + k) :
    chance w a ≤ Real.exp (k/w) * chance w b := by
  have p : 0 < max w a := lt_max_of_lt_left hw
  have q : 0 < max w b := lt_max_of_lt_left hw
  rw [chance,chance,← one_div,← div_eq_mul_inv,div_le_div_iff₀ p q,one_mul]
  have frac : k ≤ k / w * max w a := by
    exact le_trans (le_of_eq (div_mul_cancel₀ k hw.ne').symm)
      (mul_le_mul_of_nonneg_left (le_max_left ..) (div_nonneg hk hw.le))
  calc
    max w b ≤ max w a + k := max_le
      (le_add_of_le_of_nonneg (le_max_left ..) hk)
      (near.trans (add_le_add_left (le_max_right ..) _))
    _ ≤ (k/w + 1) * max w a := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) p.le

def prefixTilt (w : ℝ) (D : Finset E) (L : Finset Y) (h : ℕ) (M : E ≃ Y) :=
  ∏ i ∈ range h, chance w (count D L M - i)

omit [Fintype E] [Fintype Y] [DecidableEq E] in
theorem prefix_nonneg (hw : 0 < w) (D : Finset E) (L : Finset Y) (h : ℕ)
    (M : E ≃ Y) : 0 ≤ prefixTilt w D L h M :=
  prod_nonneg (fun _ _ => chance_nonneg hw _)

omit [Fintype E] [Fintype Y] in
theorem prefix_switch (hw : 0 < w) (short : (h : ℝ) * (d+2 : ℝ) ≤ w)
    (D : Finset E) (L : Finset Y) (M : E ≃ Y) (x : E) (p : Fin (d+1) → E) :
    prefixTilt w D L h (switch x p M) ≤ 3 * prefixTilt w D L h M := by
  let t := (d+2 : ℝ) / w
  have near := (abs_le.mp (count_switch D L M x p)).1
  have exp : Real.exp t ^ h ≤ 3 := by
    rw [← Real.exp_nat_mul]
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
    rw [show t = (d+2 : ℝ)/w from rfl,← mul_div_assoc,div_le_iff₀ hw,one_mul]
    exact short
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp (prefix_nonneg hw _ _ _ _))
  unfold prefixTilt
  rw [← card_range h] at exp
  calc
    _ ≤ ∏ i ∈ range h, (Real.exp t * chance w (count D L M - i)) :=
      prod_le_prod₀ (fun _ _ => chance_nonneg hw _)
        (fun i _ => chance_tilt hw (by positivity) (by linarith))
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range]

theorem prefix_step (r : Regular P B J) (hw : 0 < w)
    (D : Finset E) (L : Finset Y) (h : ℕ) (A : (E ≃ Y) → Prop) :
    part P (prefixTilt w D L (h+1)) A ≤ w⁻¹ * part P (prefixTilt w D L h) A := by
  unfold part
  rw [mul_sum]
  refine sum_le_sum fun M _ => ?_
  rw [show prefixTilt w D L (h+1) M =
    prefixTilt w D L h M * chance w (count D L M - h) from prod_range_succ ..]
  rw [← mul_assoc,mul_comm w⁻¹]
  exact mul_le_mul_of_nonneg_left (chance_bound hw _)
    (mul_nonneg (mul_nonneg (weight_nn r.nn _) (bit_nn _)) (prefix_nonneg hw _ _ _ _))

/-- One more proposal after a particular ordered prefix, under an
arbitrary frozen active tuple. Here w is the floor D_i / 3. -/
theorem prefix_cap (r : Regular P B J) (a : Band B J η l d)
    (hw : 0 < w) (short : (S.card : ℝ) * (d+2 : ℝ) ≤ w)
    (size : F.card + S.card ≤ l) (sep : Disjoint D F) (τ : E → Y)
    (L : Finset Y) (fresh : y ∉ S) :
    part P (prefixTilt w D L (insert y S).card) (observed D F τ (insert y S)) ≤
      (9 * (∑ x ∈ D, P x y) / w) * part P (prefixTilt w D L S.card) (observed D F τ S) := by
  rw [card_insert_of_notMem fresh]
  refine (prefix_step r hw D L _ _).trans ?_
  have hit := partner_cap r a (prefix_nonneg hw D L S.card) (prefix_switch hw short D L)
    size sep τ fresh
  refine (mul_le_mul_of_nonneg_left hit (inv_nonneg.mpr hw.le)).trans_eq ?_
  ring

end RotaPacking.Walk
