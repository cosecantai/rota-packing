module

public import RotaRectangular.Packing.SmallHall
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The larger Hall witnesses. The complement of a possible neighbourhood
is large enough to pay for all choices of both sides of the cut. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

theorem Law.union_support {Ω I : Type*} [Fintype Ω] (P : Law Ω)
    (S : Finset I) (f : I → Ω → Prop) {A : Ω → Prop}
    (cover : ∀ a, P.w a ≠ 0 → A a → ∃ i ∈ S, f i a) :
    P.pr A ≤ ∑ i ∈ S, P.pr (f i) := by
  rw [P.pr_eq A (fun a => P.w a ≠ 0 ∧ A a) (fun a ha => by simp [ha])]
  exact P.union_bound S f (fun a h => cover a h.1 h.2)

namespace Bipartite

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {G : X → Finset Y} {U : Finset Y} {h s k u v j : ℕ} {w b q : ℝ}

def largeDensity (G : X → Finset Y) (U : Finset Y) (s k : ℕ) (b : ℝ) :=
  ∀ S : Finset X, S.card = s → ∀ Z ⊆ U, Z.card = k → b/5 * k ≤ edges G S Z

theorem choose_upper (jk : j ≤ k) (q1 : 1 ≤ q) (uq : (u:ℝ) ≤ k * q) :
    (u.choose j : ℝ) ≤ Real.exp (k * (1 + Real.log q)) := by
  have qp : 0 < q := by linarith
  have fac := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) j
  have exp : q^k = Real.exp (k * Real.log q) := by rw [Real.exp_nat_mul,Real.exp_log qp]
  calc
    _ ≤ (u:ℝ)^j / j.factorial := Nat.choose_le_pow_div _ _
    _ ≤ ((k:ℝ)*q)^j / j.factorial := by gcongr
    _ = ((k:ℝ)^j / j.factorial) * q^j := by rw [mul_pow]; ring
    _ ≤ Real.exp k * q^k := mul_le_mul fac (pow_le_pow_right₀ q1 jk)
      (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [exp,← Real.exp_add]; congr 1; ring

theorem large_cost (su : s ≤ u) (uv : u < v) (ks : k + s = v + 1)
    (q1 : 1 ≤ q) (vq : (v:ℝ) ≤ k * q)
    (many : 1000 ≤ h) (high : 100 * (1 + Real.log q) ≤ h) :
    (u.choose s : ℝ) * v.choose k * Real.exp (-(h * (k : ℝ) / 5)) ≤
      Real.exp (-(10 * (k : ℝ))) := by
  have uq := (Nat.cast_le.mpr uv.le).trans vq
  rw [← Nat.choose_symm su]
  have left := choose_upper (by omega : u-s ≤ k) q1 uq
  have right := choose_upper (le_refl k) q1 vq
  refine (mul_le_mul_of_nonneg_right (mul_le_mul left right (by positivity) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have m : (1000:ℝ) ≤ h := by exact_mod_cast many
  have pk := Nat.cast_nonneg (α:=ℝ) k
  linarith [mul_le_mul_of_nonneg_right high pk,mul_le_mul_of_nonneg_right m pk]

theorem large_hall (hw : 0 < w) (room : roomFor G h w)
    (allowed : ∀ x, G x ⊆ U) (bp : 0 < b) (limit : ∀ x, ((G x).card : ℝ) ≤ b)
    (density : largeDensity G U s k b) (su : s ≤ Fintype.card X) (uv : Fintype.card X < U.card)
    (ks : k + s = U.card + 1) (q1 : 1 ≤ q) (vq : (U.card:ℝ) ≤ k * q)
    (many : 1000 ≤ h) (high : 100 * (1 + Real.log q) ≤ h) :
    (rowLaw hw G h).pr (badSize s) ≤ Real.exp (-(10 * (k : ℝ))) := by
  let L := univ.powersetCard s (α := X)
  let R := U.powersetCard k
  let A (p : Finset X × Finset Y) (a : Draws h X Y) :=
    ∀ x ∈ p.1, Disjoint (picked a x) p.2
  have cover (a : Draws h X Y) (ha : (rowLaw hw G h).w a ≠ 0) (bad : badSize s a) :
      ∃ p ∈ L ×ˢ R, A p a := by
    obtain ⟨S,hs,m⟩ := bad
    let Z := U \ S.biUnion (picked a)
    have sub : S.biUnion (picked a) ⊆ U := by
      intro y hy
      obtain ⟨x,_,he⟩ := mem_biUnion.mp hy
      exact allowed x (picked_sub ha x he)
    have eq : Z.card = k := by
      rw [show Z = U \ S.biUnion (picked a) from rfl,card_sdiff_of_subset sub]
      have := m.deficit
      omega
    refine ⟨(S,Z),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,
      mem_powersetCard.mpr ⟨sdiff_subset,eq⟩⟩,fun x hx => ?_⟩
    exact disjoint_left.mpr (fun y hy hz =>
      (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨x,hx,hy⟩))
  have each (p : Finset X × Finset Y) (hp : p ∈ L ×ˢ R) :
      (rowLaw hw G h).pr (A p) ≤ Real.exp (-(h * (k:ℝ) / 5)) := by
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hr
    have lower := density _ (mem_powersetCard.mp hl).2 _ sub eq
    refine (miss_row hw room limit p.1 p.2).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [le_div_iff₀ bp]
    linarith [mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) h)]
  refine ((rowLaw hw G h).union_support (L ×ˢ R) A cover).trans ((sum_le_sum each).trans ?_)
  simp only [sum_const,nsmul_eq_mul,card_product,L,R,card_powersetCard,card_univ,Nat.cast_mul]
  exact large_cost su uv ks q1 vq many high

end Bipartite
end RotaPacking
