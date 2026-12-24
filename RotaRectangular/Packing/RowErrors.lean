module

public import RotaRectangular.Packing.SizeBounds

/-! Explicit estimates for the switching and coin errors in each row. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local RotaPacking.Walk

namespace RotaPacking.Design.Size

variable {n : ℕ} (s : Size n) {d : ℕ}
include s

theorem one_b (t : ℕ) : 1 ≤ s.b t := by linarith [s.rank_big,s.b_rank t]

theorem small_b {c : ℝ} {j : ℕ} (h : c ≤ 10^50) (e : j ≤ 63) (t : ℕ) :
    c*s.z^j / s.b t ≤ 1 :=
  (div_le_one (s.b_pos _)).mpr ((s.big_rank h e).trans (s.b_rank _))

theorem exceptional_sq (t : ℕ) : exceptional s.z ≤ 1/(s.b t)^2 := by
  have zp := s.zp
  have bp := s.b_pos t
  refine le_trans ?_ (one_div_le_one_div_of_le (pow_pos bp 2)
    (pow_le_pow_left₀ bp.le (s.b_le t) 2))
  rw [s.nz,← Real.exp_nat_mul,one_div,← Real.exp_neg,exceptional,Real.exp_le_exp]
  push_cast; linarith

theorem exceptional_linear (t : ℕ) : exceptional s.z ≤ 1/s.b t :=
  (s.exceptional_sq t).trans (one_div_le_one_div_of_le (s.b_pos _)
    (le_self_pow₀ (s.one_b t) (by decide)))

theorem exceptional_loss (t : ℕ) :
    exceptional s.z + (1+3*s.b t)*exceptional s.z ≤ 5/s.b t := by
  have h := (le_div_iff₀ (pow_pos (s.b_pos t) 2)).mp (s.exceptional_sq t)
  have q : s.b t * exceptional s.z ≤ 1/s.b t := by
    rw [le_div_iff₀ (s.b_pos _)]
    linarith
  rw [show 5/s.b t = 5*(1/s.b t) by ring]
  linarith [s.exceptional_linear t]

theorem edge_bound (t : ℕ) :
    edgeError switchCap s.z (s.b t) ≤ 100000000000*s.z^2/s.b t := by
  have bp := s.b_pos t
  unfold edgeError Walk.gap switchCap
  field_simp
  nlinarith [s.z1]

theorem edge_nn (t : ℕ) : 0 ≤ edgeError switchCap s.z (s.b t) := by
  have bp := s.b_pos t
  unfold edgeError Walk.gap switchCap
  positivity

theorem edge_small (t : ℕ) : edgeError switchCap s.z (s.b t) ≤ 1 :=
  (s.edge_bound t).trans (s.small_b (by norm_num) (by decide) _)

theorem coin_bound (t : ℕ) (dd : (d:ℝ) ≤ 21*s.z) :
    coinError d (invCap (s.b t)) (exceptional s.z) ≤ 1000000*s.z^2/s.b t := by
  have bp := s.b_pos t
  have zp := s.zp
  have h := s.exceptional_linear t
  have nn : 0 ≤ exceptional s.z := (Real.exp_pos _).le
  unfold coinError Reciprocal.meanCost invCap
  calc
    _ ≤ 21*s.z*(2*(21*s.z)*(10/s.b t/2)) +
        (2+4*(21*s.z))*(21*s.z*(16*(10/s.b t/2))) +
        (1+21*s.z)*(2*(1/s.b t)) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [s.z1]

theorem total_bound (t : ℕ) (dd : (d:ℝ) ≤ 21*s.z) {ε : ℝ} (he : 0 ≤ ε) :
    totalError d (invCap (s.b t)) (exceptional s.z) ε ≤ 1000000*s.z^2/s.b t + 2*ε := by
  have h := s.coin_bound t dd
  have le := h.trans (s.small_b (by norm_num) (by decide) t)
  unfold totalError
  linarith [mul_le_mul_of_nonneg_left le he]

theorem accuracy_bound (t : ℕ) : accuracy s.z (s.b t) ≤ 1000000000000*s.z^2/s.b t := by
  have h := s.total_bound t (d:=1) (by push_cast;linarith [s.z1])
    (ε:=2*edgeError switchCap s.z (s.b t)) (by linarith [s.edge_nn t])
  change totalError 1 (invCap (s.b t)) _ _ ≤ _
  have bp := s.b_pos t
  refine h.trans ?_
  calc
    _ ≤ 1000000*s.z^2/s.b t + 2*(2*(100000000000*s.z^2/s.b t)) := by
      gcongr; exact s.edge_bound t
    _ ≤ _ := by field_simp; nlinarith

theorem row_cost (t : ℕ) :
    Main.loss (s.b t) (exceptional s.z) (accuracy s.z (s.b t)) (exceptional s.z) ≤
      4/s.b t * (c0*s.z^2) := by
  have bp := s.b_pos t
  have h : 1000000000000*s.z^2/s.b t + 5/s.b t ≤ 4/s.b t * (c0*s.z^2) := by
    unfold c0
    field_simp
    nlinarith [s.z1]
  unfold Main.loss
  linarith [s.accuracy_bound t,s.exceptional_loss t]

theorem row_tiny (t : ℕ) :
    Main.loss (s.b t) (exceptional s.z) (accuracy s.z (s.b t)) (exceptional s.z) ≤ 1 := by
  refine (s.row_cost t).trans ?_
  rw [show 4/s.b t * (c0*s.z^2) = (4*c0)*s.z^2/s.b t by ring]
  exact s.small_b (by unfold c0;norm_num) (by decide) _

theorem local_bound (t : ℕ) (small : d ≤ s.k) :
    localError s.z (s.b t) d + (d:ℝ)^2*invCap (s.b t) ≤ s.δ t := by
  have dd := (Nat.cast_le.mpr small).trans s.k_high
  have e := s.edge_nn t
  have h := s.total_bound t dd (ε:=2*d*edgeError switchCap s.z (s.b t)) (by positivity)
  have bp := s.b_pos t
  have zp := s.zp
  refine (add_le_add_left h _).trans ?_
  calc
    _ ≤ 1000000*s.z^2/s.b t +
        2*(2*(21*s.z)*(100000000000*s.z^2/s.b t)) +
        (21*s.z)^2*invCap (s.b t) := by
      have nn : 0 ≤ invCap (s.b t) := by unfold invCap; positivity
      gcongr
      exact s.edge_bound t
    _ ≤ _ := by
      unfold invCap δ
      field_simp
      nlinarith [s.z1,mul_le_mul_of_nonneg_left s.z1 (sq_nonneg s.z)]

end RotaPacking.Design.Size
