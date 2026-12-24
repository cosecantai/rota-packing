module

public import RotaRectangular.Packing.ScaleSums

/-! Numerical parameters. The three multipliers are fixed independently
of the order and of the matroids. Writing n as x^128 allows rough
eventual inequalities to be proved using natural powers alone. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main

namespace RotaPacking.Design

def c0 : ℝ := 10000000000000000
def K : ℝ := 1000000000000000000 * tolerance c0
def a : ℝ := 1000000000000000000 * K
def F : ℝ := 10000000000000000000000000

theorem c0_nn : 0 ≤ c0 := by unfold c0; norm_num
theorem tol_one : 1 ≤ tolerance c0 := tol_large c0_nn
theorem K_large : 1000000000000000000 ≤ K := by unfold K; linarith [tol_one]
theorem K_pos : 0 < K := by linarith [K_large]
theorem K_le_a : K ≤ a := by unfold a; linarith [K_pos]
theorem a_one : 1 ≤ a := by linarith [K_le_a,K_large]
theorem F_one : 1 ≤ F := by unfold F; norm_num
theorem multiplier_one : 1 ≤ a*F := one_le_mul_of_one_le_of_one_le a_one F_one

structure Size (n : ℕ) where
  z : ℝ
  x : ℝ
  log : z = Real.log n
  exp : x = Real.exp (z/128)
  order : (n:ℝ) = x ^ 128
  big : 100000 ≤ z
  compare : z ≤ x
  large : 10^50 ≤ x
  enough : a ≤ x

theorem sufficiently_large :
    ∃ N : ℕ, ∀ n ≥ N, Nonempty (Size n) := by
  let B : ℝ := 10^50 + a
  refine ⟨⌈Real.exp B⌉₊,?_⟩
  intro n hn
  have hB : Real.exp B ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have np := (Real.exp_pos _).trans_le hB
  let z := Real.log n
  let x := Real.exp (z/128)
  have ez : Real.exp z = n := Real.exp_log np
  have large : B ≤ z := Real.exp_le_exp.mp (by rw [ez];exact hB)
  have big : 100000 ≤ z := by unfold B at large; linarith [a_one]
  have compare : z ≤ x := by
    have t := Real.pow_div_factorial_le_exp (z/128) (by linarith) 2
    norm_num at t
    unfold x
    nlinarith
  refine ⟨⟨z,x,rfl,rfl,?_,big,compare,?_,?_⟩⟩
  · unfold x
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show 128*(z/128)=z by ring,ez]
  · unfold B at large; linarith [a_one]
  · unfold B at large; linarith

namespace Size

variable {n : ℕ} (s : Size n)

def w := Real.sqrt (s.z/n)
def r (_s : Size n) := a * errorScale n
def m (_s : Size n) := width (a*F) n
def u := F * s.r / n
def μ := s.u * s.r
def B := s.r / 10000000000
def β := 54 / s.r
def b := scale n s.r
def k := ⌈20 * s.z⌉₊
def l := ⌈1000000 * s.z⌉₊
def δ (t : ℕ) := 1000000000000000000*s.z^3 / s.b t

include s

theorem zp : 0 < s.z := by linarith [s.big]
theorem xp : 0 < s.x := s.zp.trans_le s.compare
theorem z1 : 1 ≤ s.z := by linarith [s.big]
theorem x1 : 1 ≤ s.x := s.z1.trans s.compare
theorem xn : s.x ≤ n := by
  rw [s.order]
  exact le_self_pow₀ s.x1 (by decide)
theorem np : 0 < (n:ℝ) := s.xp.trans_le s.xn
theorem n2 : 2 ≤ n := by
  exact_mod_cast (show (2:ℝ) ≤ n by linarith [s.big,s.compare,s.xn])
theorem nz : (n:ℝ) = Real.exp s.z := by rw [s.log,Real.exp_log s.np]
theorem Kx : K ≤ s.x := K_le_a.trans s.enough
theorem Fx : F ≤ s.x := by unfold F; linarith [s.large]

theorem pow {u v : ℕ} (le : u ≤ v) : s.x^u ≤ s.x^v :=
  pow_le_pow_right₀ s.x1 le

theorem wp : 0 < s.w := Real.sqrt_pos_of_pos (div_pos s.zp s.np)

theorem ws : s.w^2 = s.z/n := Real.sq_sqrt (div_pos s.zp s.np).le

theorem wn : s.w*n = errorScale n := by
  unfold errorScale
  rw [← s.log]
  have np := s.np
  have zp := s.zp
  have wp := s.wp
  rw [eq_comm,Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),mul_pow,s.ws]
  field_simp

theorem r_def : s.r = a * errorScale n := rfl
theorem m_def : s.m = width (a*F) n := rfl
theorem rw_eq : s.r = a*s.w*n := by rw [s.r_def,← s.wn,mul_assoc]
theorem rp : 0 < s.r := by
  rw [s.rw_eq]
  exact mul_pos (mul_pos (by linarith [a_one]) s.wp) s.np
theorem up : 0 < s.u := div_pos (mul_pos (by linarith [F_one]) s.rp) s.np
theorem μp : 0 < s.μ := mul_pos s.up s.rp
theorem ratio : s.r^2/n = a^2*s.z := by
  have := s.np
  rw [s.rw_eq,mul_pow,mul_pow,s.ws]
  field_simp
theorem μ_def : s.μ = F*(a^2*s.z) := by
  rw [μ,u,← s.ratio]
  ring
theorem u_def : s.u = F*a*s.w := by
  rw [u,s.rw_eq]
  have := s.np
  field_simp

end Size
end RotaPacking.Design
