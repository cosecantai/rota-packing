module

public import RotaRectangular.Packing.Failure

/-! Finite scale conditions stated without outcome events. All entries
are data of the pattern, numerical inequalities, or the one-step law
of the main construction. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking.Late

def rare (z : ℝ) := Real.exp (-8*z)

theorem rare_pos (z : ℝ) : 0 < rare z := Real.exp_pos _

structure Parameters (n m : ℕ) where
  I : Finset (Fin n)
  d : Scheme n
  q : Fin n → ℝ
  P : Fin n → Law (Finset (Fin n))
  k : ℕ
  δ : ℕ → ℝ
  r : ℝ
  μ : ℝ
  u : ℝ
  β : ℝ
  B : ℝ
  copies : ℕ
  freq : ℕ
  cut : Fin m → ℕ
  pair : ℝ
  label : Fin n → ℝ

variable {n m : ℕ}

def pairCost (n k : ℕ) (b r u z a : ℝ) :=
  2 * (a * ((n / b)^k * (2 * (2*r/n)^(2*k))) + (a * (b+k) * u)^100) +
    Real.exp (-(z^3)/2)

def labelCost (n : ℕ) (b r z a : ℝ) :=
  (a / b)^100 * (4 * (2*r/n)^100 + Real.exp (-(z^3)/2))

structure Estimates (p : Run n m) (s : Parameters n m) : Prop where
  main : Calibrated p s.q s.P
  heights : Heights p.A s.r
  rank : 2000 ≤ s.r
  localScale : Scale p s.q s.k s.δ
  cost : costSmall p s.k
  many : 100 ≤ s.k
  size : s.k ≤ p.l
  cells : ∀ i, 0 < s.d.h i → CellScale p s.q s.d s.k s.β i
  cap : 0 ≤ s.β
  budget : within p.A s.d s.B
  nonneg : 0 ≤ s.B
  marks : 0 ≤ s.u
  prob : ∀ i ∈ s.I, 1-s.q i = s.u
  funds : Funds n s.copies s.freq s.μ p.z
  columns : ∀ j, ColumnScale p.A s.q s.d s.I j s.u s.μ s.β s.copies (s.cut j)
  frequency : ∀ i ∈ s.I, loadCeiling p s.r i ≤ s.freq
  pairLimit : 0 < s.pair
  skip : ∀ i ∈ s.I, s.d.h i = 0
  restriction : ∀ i ∉ s.I, Restricted p s.q i
  hallScale : ∀ i ∉ s.I, HallScale p.A s.d s.r s.k i
  leftSize : ∀ i ∉ s.I, (s.k:ℝ) ≤ slack p.A i*s.r/2000
  rightSize : ∀ i ∉ s.I, 0 < Main.density p.A i*s.r
  labelLimit : ∀ i ∉ s.I, 100 ≤ s.label i
  enough : ∀ i ∉ s.I, 4000*s.k*s.label i ≤ Main.density p.A i*s.r
  shared : ∀ j l, j ≠ l → pairCost n s.k s.pair s.r s.u p.z
    (early p.A s.I j ∩ early p.A s.I l).card ≤ rare p.z
  common : ∀ o ∉ s.I, ∀ i ∉ s.I, i ≠ o → labelCost n (s.label o) s.r p.z
    (holesAt p.A o ∩ holesAt p.A i).card ≤ rare p.z
  sparse : ∑ l ∈ Icc 9 s.k, sparseCost n l s.r p.z ≤ rare p.z
  left : 2 * (36000*s.B/s.r)^s.k + Real.exp (-(p.z^3)/2) ≤ rare p.z
  right : rightCost n s.k s.B s.β p.z ≤ rare p.z
  hall : ∀ o ∉ s.I, hallCost p.A s.r s.k o ≤ rare p.z

namespace Estimates

variable {p : Run n m} {s : Parameters n m} (w : Estimates p s)

include w

theorem one : 1 ≤ s.k := (by norm_num : 1 ≤ 100).trans w.many

theorem large : 10 ≤ p.z := (w.main.horizon n le_rfl).log

theorem order : (n:ℝ) ≤ Real.exp p.z := (w.main.horizon n le_rfl).order

theorem width : (m:ℝ) ≤ Real.exp p.z := (Nat.cast_le.mpr w.heights.width.le).trans w.order

theorem late_of_draw {i : Fin n} (pos : 0 < s.d.h i) : i ∉ s.I :=
  fun hi => pos.ne' (w.skip i hi)

theorem ratio : Real.exp (-(p.z^3)/2) ≤ Real.exp (-10*p.z) := by
  rw [Real.exp_le_exp]
  have hz : 0 ≤ p.z := by linarith [w.large]
  nlinarith [mul_le_mul_of_nonneg_right
    (show 20 ≤ p.z^2 by nlinarith [w.large]) hz]

theorem early_cost (j : Fin m) :
    2 * earlyBudget p.A s.I j s.μ + Real.exp (-(p.z^3)/2) ≤ rare p.z := by
  have le := (counts w.main w.funds s.I j).all_early w.funds.large
  have lo : Real.exp (-98*p.z) ≤ Real.exp (-10*p.z) := Real.exp_le_exp.mpr (by linarith [w.large])
  have hi : 13 * Real.exp (-10*p.z) ≤ rare p.z := by
    have e : 13 ≤ Real.exp (2*p.z) := by linarith [Real.add_one_le_exp (2*p.z),w.large]
    refine (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,rare,Real.exp_le_exp]
    linarith
  unfold earlyBudget
  linarith [w.ratio]

theorem frequency_cost :
    (n:ℝ)^2 * ((n+1:ℝ)*failure p.z) ≤ rare p.z := by
  have hi : (n:ℝ)+1 ≤ Real.exp (2*p.z) := by
    rw [two_mul,Real.exp_add]
    have := w.order
    nlinarith [Real.add_one_le_exp p.z,w.large]
  have e := (mul_le_mul (pow_le_pow_left₀ (by positivity) w.order 2)
    (mul_le_mul_of_nonneg_right hi (show 0 ≤ failure p.z from (Real.exp_pos _).le))
    (by unfold Main.failure; positivity) (by positivity))
  refine e.trans ?_
  rw [Main.failure,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,rare,Real.exp_le_exp]
  push_cast
  linarith [w.large]

end Estimates
end RotaPacking.Late
