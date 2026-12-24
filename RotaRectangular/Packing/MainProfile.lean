module

public import RotaRectangular.Packing.Scene
public import RotaRectangular.Packing.RowErrors

/-! Calibration of the actual main run. These estimates hold for
every system of row ranks on the selected pattern. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular RotaPacking.Main RotaPacking.Walk

namespace RotaPacking.Design

theorem tol_pos : 0 < tolerance c0 := by linarith [tol_one]

namespace Size

variable {n : ℕ} (s : Size n)
include s

theorem root_small (t : ℕ) : s.root t ≤ 1 := by
  refine (s.root_high t).trans ?_
  rw [div_le_one (pow_pos s.xp _)]
  exact one_le_pow₀ s.x1

theorem deviation_bound (t : ℕ) :
    Main.deviation c0 s.z (s.b t) 1 ≤ 2*tolerance c0*s.root t := by
  have h : s.z/s.b t ≤ s.root t := by
    rw [← s.root_sq]
    nlinarith [s.root_small t,s.root_pos t]
  unfold Main.deviation
  rw [one_mul]
  change tolerance c0 * (s.root t + _) ≤ _
  linarith [mul_le_mul_of_nonneg_left h tol_pos.le]

theorem deviation_small (t : ℕ) : Main.deviation c0 s.z (s.b t) 1 ≤ 1 := by
  refine (s.deviation_bound t).trans ?_
  have h : 2*tolerance c0 ≤ s.x := by
    refine le_trans ?_ s.Kx
    unfold K
    linarith [tol_pos]
  calc
    _ ≤ s.x*(1/s.x^31) := mul_le_mul h (s.root_high _) (s.root_pos _).le s.xp.le
    _ ≤ _ := by rw [mul_one_div,div_le_one (pow_pos s.xp _)]; exact s.xpow (by decide)

theorem horizon (t : ℕ) (ht : t ≤ n) :
    Horizon n s.m t s.b (fun j => accuracy s.z (s.b j)) s.z c0 (s.b t) s.l := by
  refine ⟨?_,s.m_small,s.b_large t,s.deviation_small t⟩
  exact ⟨ht,by linarith [s.big],s.nz.le,s.depth,c0_nn,s.b_pos t,
    fun _ h => scale_anti _ _ h.le,decay s.rp ht,fun j _ => s.row_tiny j,
    fun j _ => s.row_cost j⟩

theorem root_product (t : ℕ) : (s.root t)^2 * s.b t = s.z :=
  (eq_div_iff (s.b_pos _).ne').mp (s.root_sq _)

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s)

theorem coins_big (i : Fin n) :
    10000000*s.z ≤ coinGap n (w.A i) (s.q i)^2 * s.b i.val := by
  have h : 10000000 ≤ (K/4)^2 := by nlinarith [K_large]
  calc
    _ ≤ (K/4)^2*s.z := mul_le_mul_of_nonneg_right h s.zp.le
    _ = (K/4*s.root i.val)^2 * s.b i.val := by rw [mul_pow,mul_assoc,s.root_product]
    _ ≤ _ := by
      have kp := K_pos
      have rp := s.root_pos i.val
      have bp := s.b_pos i.val
      gcongr
      exact w.coin_low i

theorem load (i : Fin n) :
    32*Main.deviation c0 s.z (s.b i.val) 1 ≤ coinGap n (w.A i) (s.q i) := by
  refine le_trans ?_ (w.coin_low i)
  have h : 64*tolerance c0 ≤ K/4 := by unfold K; linarith [tol_pos]
  linarith [s.deviation_bound i.val,mul_le_mul_of_nonneg_right h (s.root_pos i.val).le]

theorem room (i : Fin n) :
    Room n s.m (s.b i.val) s.z c0 (coinGap n (w.A i) (s.q i)) s.l :=
  ⟨by linarith [s.rank_big,s.b_rank i.val],s.b_le i.val,
    (w.pos i).trans_le (w.coin_range i).1,s.l_high,s.edge_small _,w.load i,w.coins_big i⟩

theorem calibrated {ρ : Ranks n s.m} (rows : ∀ j, RowRank n n (ρ j)) :
    Calibrated (w.run ρ) s.q s.P :=
  make_calibrated rows s.horizon w.room
    (fun i j => rank_window w.heights i.isLt.le j) s.q_range s.marks

end Scene
end RotaPacking.Design
