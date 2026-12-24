module

public import RotaRectangular.Packing.Cut
public import RotaRectangular.Packing.RowDensity

/-! Passing from normalized lists to the actual graph. Each row weight
is divided by a final rank within one part in a thousand of r. The
right degree statement is for the whole token alphabet. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Bipartite

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  {G H : X → Finset Y} {U : Finset Y} {r J α τ : ℝ} {V : Matrix X Y ℝ}

structure Weighted (V : Matrix X Y ℝ) (G : X → Finset Y) (U : Finset Y)
    (r J α τ : ℝ) : Prop where
  rank : 0 < r
  base : 0 < J
  size : α = J*Fintype.card X
  allowed : τ = J*U.card
  big : 1 ≤ τ*r
  fewer : Fintype.card X < U.card
  entry : ∀ x y, 999/1000*r * V x y ≤ bit (y ∈ G x) ∧
    bit (y ∈ G x) ≤ 1001/1000*r * V x y
  left : ∀ x, |(∑ y ∈ U, V x y) - τ| ≤ τ/1000
  right : ∀ y, |(∑ x, V x y) - α| ≤ α/1000
  cut : ∀ S : Finset X, ∀ Z : Finset Y, Z ⊆ U →
    ∑ x ∈ S, ∑ y ∈ Z, V x y ≤ J*S.card*Z.card +
      1/1000 * Real.sqrt (α*τ) * Real.sqrt ((S.card:ℝ)*Z.card)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem degree_transfer {I : Type*} {v f : I → ℝ} {u : ℝ} (S : Finset I)
    (pos : 0 < r) (entry : ∀ i, 999/1000*r*v i ≤ f i ∧ f i ≤ 1001/1000*r*v i)
    (le : |(∑ i ∈ S, v i)-u| ≤ u/1000) :
    997/1000*(u*r) ≤ ∑ i ∈ S, f i ∧ ∑ i ∈ S, f i ≤ 1003/1000*(u*r) := by
  have lo := sum_le_sum (s:=S) (fun i _ => (entry i).1)
  have hi := sum_le_sum (s:=S) (fun i _ => (entry i).2)
  rw [← mul_sum] at lo hi
  obtain ⟨h1,h2⟩ := abs_le.mp le
  have hn : 0 ≤ u := by linarith
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 pos.le,
    mul_le_mul_of_nonneg_left h2 pos.le,mul_nonneg hn pos.le]

omit [Fintype Y] in
theorem degree_bits (G : X → Finset Y) (y : Y) :
    (degree G y:ℝ) = ∑ x, bit (y ∈ G x) := by
  have eq : (∑ x, bit (y ∈ G x)) = ∑ x, if y ∈ G x then (1:ℝ) else 0 :=
    sum_congr rfl fun x _ => by by_cases he : y ∈ G x <;> simp [he]
  rw [eq,sum_boole]
  rfl

namespace Weighted

variable (w : Weighted V G U r J α τ)
include w

omit [Fintype Y] [DecidableEq Y] in
theorem nonneg : 0 ≤ α ∧ 0 ≤ τ := by
  have := w.base
  rw [w.size,w.allowed]
  constructor <;> positivity

omit [Fintype Y] in
theorem left_size (x : X) :
    997/1000*(τ*r) ≤ (G x ∩ U).card ∧ ((G x ∩ U).card:ℝ) ≤ 1003/1000*(τ*r) := by
  rw [inter_comm,← bit_sum]
  exact degree_transfer U w.rank (w.entry x) (w.left x)

omit [Fintype Y] in
theorem right_size (y : Y) :
    997/1000*(α*r) ≤ degree G y ∧ (degree G y:ℝ) ≤ 1003/1000*(α*r) := by
  rw [degree_bits]
  exact degree_transfer univ w.rank (fun x => w.entry x y) (w.right y)

omit [Fintype Y] in
theorem weighted_cut (S : Finset X) (Z : Finset Y) (sub : Z ⊆ U) :
    edges G S Z ≤ 1001/1000*r * (J*S.card*Z.card +
      1/1000 * Real.sqrt (α*τ) * Real.sqrt ((S.card:ℝ)*Z.card)) := by
  have p := w.rank
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.cut S Z sub) (by positivity))
  rw [edges,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [inter_comm,← bit_sum,mul_sum]
  exact sum_le_sum fun y _ => (w.entry x y).2

omit [Fintype Y] in
theorem cut_upper (S : Finset X) (Z : Finset Y) (sub : Z ⊆ U) :
    edges G S Z ≤ (r*J)*S.card*Z.card +
      1/100 * Real.sqrt ((τ*r) * (r*J * Fintype.card X) * S.card * Z.card) := by
  let x := (S.card:ℝ)
  let y := (Z.card:ℝ)
  have p := w.rank
  have j := w.base
  obtain ⟨na,nt⟩ := w.nonneg
  have xs : J*x ≤ α := by
    rw [w.size]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ S)) j.le
  have ys : J*y ≤ τ := by
    rw [w.allowed]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) j.le
  have nx : 0 ≤ x := Nat.cast_nonneg _
  have ny : 0 ≤ y := Nat.cast_nonneg _
  have s : J*x*y ≤ Real.sqrt (α*τ) * Real.sqrt (x*y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have bd := mul_le_mul xs ys (by positivity) na
    linarith [mul_le_mul_of_nonneg_right bd (mul_nonneg nx ny)]
  have eq : Real.sqrt ((τ*r) * (r*J * Fintype.card X) * x * y) =
      r * (Real.sqrt (α*τ)*Real.sqrt (x*y)) := by
    rw [show τ*r * (r*J*Fintype.card X) * x * y = r^2*(α*τ)*(x*y) by rw [w.size]; ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq p.le]
    ring
  refine (w.weighted_cut S Z sub).trans ?_
  change 1001/1000*r*(J*x*y + 1/1000*Real.sqrt (α*τ)*Real.sqrt (x*y)) ≤
    (r*J)*x*y + 1/100*Real.sqrt (τ*r*(r*J*Fintype.card X)*x*y)
  rw [eq]
  linarith [mul_le_mul_of_nonneg_left s p.le,
    show 0 ≤ r * (Real.sqrt (α*τ) * Real.sqrt (x*y)) by positivity]

end Weighted
end RotaPacking.Bipartite
