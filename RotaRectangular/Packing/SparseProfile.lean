module

public import RotaRectangular.Packing.RareProfile

/-! Enumerating the forbidden small dense subgraphs costs less
than one reserved exceptional term per row. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local RotaPacking.Late

namespace RotaPacking.Design.Size

variable {n j : ℕ} (s : Size n)
include s

theorem k_le : s.k ≤ n := by
  have h : (s.k:ℝ) ≤ n := by rw [s.order]; exact s.k_bound.trans (s.pow (by decide))
  exact_mod_cast h

theorem sparse_base (h : j ≤ s.k) :
    (n:ℝ)^2 * (j:ℝ)^8 * (2*s.r/n)^8 ≤ 1/s.x^216 := by
  have xp := s.xp
  have rp := s.rp
  have t := (Nat.cast_le.mpr h).trans s.k_bound
  calc
    _ ≤ (n:ℝ)^2 * (s.x^2)^8 * (1/s.x^61)^8 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 8)
        (by positivity)) (pow_le_pow_left₀ (by positivity) s.rank_ratio 8)
        (by positivity) (by positivity)
    _ = _ := by rw [s.order]; field_simp

theorem sparse_main (low : 9 ≤ j) (h : j ≤ s.k) :
    (n:ℝ)^(2*j) * (j:ℝ)^(8*j) * (2*s.r/n)^(8*j) ≤ s.reserve := by
  have rp := s.rp
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (s.sparse_base h) j).trans ?_
  rw [div_pow,one_pow,← pow_mul]
  exact s.inverse (by omega)

theorem sparse_small (h : j ≤ s.k) :
    (n:ℝ)^(2*j) * (j:ℝ)^(8*j) * Real.exp (-(s.z^3)/2) ≤ s.reserve := by
  have u := (Nat.cast_le.mpr h).trans s.k_high
  have v : ((10*j:ℕ):ℝ) ≤ 210*s.z := by push_cast;linarith
  refine le_trans ?_ (s.cubic v)
  have hj : (j:ℝ) ≤ n := Nat.cast_le.mpr (h.trans s.k_le)
  rw [show 10*j = 2*j + 8*j by omega,pow_add]
  gcongr

theorem sparse_term (hj : j ∈ Icc 9 s.k) : sparseCost n j s.r s.z ≤ 5*s.reserve := by
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  unfold sparseCost
  linarith [s.sparse_main a b,s.sparse_small b]

theorem sparse : ∑ j ∈ Icc 9 s.k, sparseCost n j s.r s.z ≤ rare s.z := by
  refine (sum_le_sum fun j hj => s.sparse_term hj).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply s.reserve_bound
  have h : (Icc 9 s.k).card ≤ n := by
    rw [Nat.card_Icc]
    have := s.k_le
    omega
  nlinarith [Nat.cast_le (α:=ℝ) |>.mpr h,s.n_large]

end RotaPacking.Design.Size
