module

public import RotaRectangular.Packing.MainProfile

/-! The errors on the replay path have small total squared cost.
The same sum pays for avoiding specified tokens on the reference path. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local RotaPacking.Walk

namespace RotaPacking.Design

namespace Size

variable {n : ℕ} (s : Size n)
include s

theorem k_sq : (s.k:ℝ)^2 ≤ 441*s.z^2 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) s.k_high 2
  linarith

theorem k_tiny (t : ℕ) : (s.k:ℝ)^2 ≤ s.b t/2 := by
  linarith [s.k_sq,s.big_rank (c:=882) (d:=2) (by norm_num) (by decide),s.b_rank t]

theorem z_cube : 12 ≤ s.z^3 :=
  (by linarith [s.big] : 12 ≤ s.z).trans (le_self_pow₀ s.z1 (by decide))

theorem δ_nn (t : ℕ) : 0 ≤ s.δ t := by
  have := s.zp
  have := s.b_pos t
  unfold δ; positivity

theorem δ_tiny (t : ℕ) : s.z^3 * s.δ t ≤ 1 := by
  rw [δ,← mul_div_assoc,show s.z^3 * (1000000000000000000*s.z^3) =
    1000000000000000000*s.z^6 by ring]
  exact s.small_b (by norm_num) (by decide) _

theorem δ_small (t : ℕ) : s.δ t ≤ 1 :=
  (le_mul_of_one_le_left (s.δ_nn _) (by linarith [s.z_cube] : 1 ≤ s.z^3)).trans (s.δ_tiny _)

theorem δ_sum :
    (s.z^3)^2 * (∑ t ∈ range n, (s.δ t)^2) ≤ s.z^3/20 := by
  have rp := s.rp
  have zp := s.zp
  have e (t : ℕ) : s.δ t ^ 2 = (1000000000000000000*s.z^3/4)^2 * (4/s.b t)^2 := by
    unfold δ; ring
  simp_rw [e]
  rw [← mul_sum]
  have h : ∑ t ∈ range n, (4/s.b t)^2 ≤ 64/s.r := by
    rw [← s.b_end]
    exact decay s.rp le_rfl
  calc
    _ ≤ (s.z^3)^2 * ((1000000000000000000*s.z^3/4)^2 * (64/s.r)) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith [s.big_rank (c:=8*10^37) (d:=9) (by norm_num) (by decide)]

theorem δ_pay : ∑ t ∈ range n, (s.δ t)^2 ≤ 3/5 := by
  have z3 : 0 < s.z^3 := by linarith [s.z_cube]
  apply le_of_mul_le_mul_left _ (pow_pos z3 2)
  exact s.δ_sum.trans (by nlinarith [s.z_cube])

theorem cap (t : ℕ) : 2 * ((s.k:ℝ)^2 * invCap (s.b t)) ≤ s.δ t := by
  have bp := s.b_pos t
  unfold invCap δ
  field_simp
  linarith [s.k_sq,mul_le_mul_of_nonneg_left s.z1 (sq_nonneg s.z),sq_nonneg s.z]

theorem cap_small (t : ℕ) : (s.k:ℝ)^2 * invCap (s.b t) ≤ 1/2 :=
  by linarith [s.cap t,s.δ_small t]

theorem k_edge (t : ℕ) : (s.k:ℝ) * edgeError switchCap s.z (s.b t) ≤ 1 := by
  have ee := s.edge_nn t
  have zp := s.zp
  calc
    _ ≤ 21*s.z*(100000000000*s.z^2/s.b t) := by gcongr;exact s.k_high;exact s.edge_bound _
    _ = 2100000000000*s.z^3/s.b t := by ring
    _ ≤ _ := s.small_b (by norm_num) (by decide) _

theorem k_mark : (s.k:ℝ)*s.u ≤ 1/2 := by
  have xp := s.xp
  calc
    _ ≤ s.x^2*(1/s.x^61) := mul_le_mul s.k_bound s.u_high s.up.le (by positivity)
    _ ≤ _ := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      have h : 2 ≤ s.x^59 := by linarith [s.xpow (j:=59) (by decide),s.compare,s.big]
      linarith [mul_le_mul_of_nonneg_left h (sq_nonneg s.x)]

theorem q_power (i : Fin n) (d : ℕ) (hd : d ≤ s.k) : 1/2 ≤ s.q i ^ d := by
  by_cases hi : i ∈ s.I
  · rw [q,ite_eq_left hi]
    have h : 1-d*s.u ≤ (1-s.u)^d := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -s.u by linarith [s.u_tiny]) d
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) s.up.le,s.k_mark]
  · rw [s.q_late hi,one_pow]; norm_num

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s)

theorem k_gap (i : Fin n) : (s.k:ℝ)*coinGap n (w.A i) (s.q i) ≤ 1 := by
  have xp := s.xp
  have h := (w.coin_range i).2.trans (w.slack_small i)
  have e := (w.pos i).trans_le (w.coin_range i).1
  calc
    _ ≤ s.x^2*(1/s.x^28) := mul_le_mul s.k_bound h e.le (by positivity)
    _ ≤ _ := by rw [mul_one_div,div_le_one (pow_pos xp _)];exact s.pow (by decide)

theorem localScale (ρ : Ranks n s.m) : Scale (w.run ρ) s.q s.k s.δ :=
  ⟨s.kl.trans (Nat.le_succ _),fun i => s.k_tiny i.val,fun i => s.cap_small i.val,
    s.q_power,w.k_gap,fun i => s.k_edge i.val,fun i _ hd => s.local_bound i.val hd,
    fun t _ => s.δ_nn t,s.z_cube,fun t _ => s.δ_tiny t,s.δ_sum⟩

theorem cost (ρ : Ranks n s.m) : costSmall (w.run ρ) s.k := by
  refine le_trans (sum_le_sum ?_) s.δ_pay
  intro t _
  change 4 * ((s.k:ℝ)^2*invCap (s.b t))^2 ≤ _
  have bp := s.b_pos t
  have nn : 0 ≤ invCap (s.b t) := by unfold invCap; positivity
  linarith [pow_le_pow_left₀ (by positivity) (s.cap t) 2]

end Scene
end RotaPacking.Design
