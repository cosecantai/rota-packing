module

public import RotaRectangular.Packing.Checks
public import RotaRectangular.Packing.CoinTail

/-! Uniform bounds for the coin tests and verification that each passing
outcome gives an admissible weighted matching law. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Walk

namespace RotaPacking.Main

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq Y]
  {L : X → Finset Y} {U : Finset Y} {B γ q k b m c z : ℝ} {l : ℕ}
  {P : Law (Finset Y)}

theorem coin_compl (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1) :
    (coins p hp).map (fun S => Sᶜ) =
      coins (fun y => 1 - p y) (fun y => ⟨sub_nonneg.mpr (hp y).2,sub_le_self _ (hp y).1⟩) := by
  have ext (P Q : Law (Finset Y)) (h : ∀ S, P.w S = Q.w S) : P = Q := by
    cases P; cases Q; congr 1; exact funext h
  apply ext
  intro S
  rw [Law.mass_map]
  have eq : (fun a : Finset Y => aᶜ = S) = (fun a => a = Sᶜ) := by
    funext a
    exact propext ⟨fun h => by rw [← h,compl_compl],fun h => by rw [h,compl_compl]⟩
  rw [eq,Law.pr_singleton]
  simp [coins,coinWeight,mul_comm]

theorem full_only (marks : Marks P id (fun _ => 1) univ) {U : Finset Y}
    (hit : P.w U ≠ 0) : U = univ := by
  have ok : P.pr (fun a => univ ⊆ a) = 1 := by simpa using marks univ Subset.rfl
  have no := P.pr_compl (fun a => univ ⊆ a)
  rw [ok,sub_self] at no
  by_contra he
  have lo : P.w U ≤ P.pr (fun a => ¬ univ ⊆ a) := by
    rw [← P.pr_singleton U]
    apply P.pr_mono
    rintro _ rfl sub
    exact he (Subset.antisymm (subset_univ _) sub)
  exact hit (le_antisymm (lo.trans_eq no) (P.nn _))

namespace Balanced

variable (r : Balanced L q k B γ)
include r

theorem pass_all (late : q = 1) : Pass L q k univ := by
  have kn := r.gap
  subst q
  constructor
  · simp; positivity
  · intro x; rw [hit_total,mul_one,sub_self,abs_zero]; positivity

theorem small_errors (ok : Pass L q k U)
    (ι : I → X) (short : (Fintype.card I:ℝ) * k ≤ 1) :
    ∑ i, |fluctuation q (L (ι i)) U| ≤ 1/2 := by
  have each (i : I) (_ : i ∈ univ) : |fluctuation q (L (ι i)) U| ≤ k/10 := by
    let x := ι i
    have p : 0 < ((L x).card:ℝ) := by exact_mod_cast card_pos.mpr (r.live x)
    have qp : 0 < q := by linarith [r.low]
    rw [fluctuation,← div_eq_mul_inv,abs_div,abs_of_pos (mul_pos p qp),div_le_iff₀ (mul_pos p qp)]
    refine (ok.count x).trans ?_
    have ge := mul_le_mul_of_nonneg_left r.low (mul_pos r.gap p).le
    linarith [mul_pos r.gap p]
  refine (sum_le_sum each).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith

theorem test_tail (marks : Marks P id (fun _ => q) univ)
    (univSize : m ≤ Fintype.card Y) (sizes : ∀ x, m ≤ (L x).card) :
    P.pr (fun U => ¬ Pass L q k U) ≤
      (Fintype.card X + (1:ℝ)) * (2 * Real.exp (-(k^2 * m / 40000))) := by
  let fail (T : Finset Y) (U : Finset Y) :=
    k/100 * T.card ≤ |hits T U - T.card * q|
  have p := r.gap
  have each (T : Finset Y) (size : m ≤ T.card) :
      P.pr (fail T) ≤ 2 * Real.exp (-(k^2 * m / 40000)) := by
    refine (marks.absolute_count ⟨by linarith [r.low],r.up⟩ (subset_univ T)
      (show 0 ≤ k/100 by positivity) (by linarith [r.gap_le])).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left size (sq_nonneg k)]
  have cover (U : Finset Y) (bad : ¬ Pass L q k U) :
      fail univ U ∨ ∃ x, fail (L x) U := by
    by_contra! no
    apply bad
    constructor
    · have ne := lt_of_not_ge no.1
      simp [hits] at ne
      linarith [mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card Y))]
    · exact fun x => (lt_of_not_ge (no.2 x)).le
  have other := P.union_bound univ (fun x => fail (L x))
    (fun _ (h : ∃ x, fail (L x) _) => by obtain ⟨x,hx⟩ := h; exact ⟨x,mem_univ _,hx⟩)
  refine (P.union_two cover).trans ((add_le_add (each univ (by simpa using univSize))
    (other.trans (sum_le_sum (fun x _ => each _ (sizes x))))).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

end Balanced

theorem Balanced.ready (r : Balanced L q k (10/b) γ) (hz : 1 ≤ z)
    (hb : 0 < b) (hc : 0 ≤ c) (upper : b ≤ Real.exp z)
    (card : (Fintype.card Y:ℝ) ≤ Real.exp z) (hl : (l:ℝ) ≤ c*z)
    (small : edgeError c z b ≤ 1) :
    Ready L (Pass L q k) (10/b) (Walk.gap c z b) l (switchDepth z) := by
  refine ⟨fun _ => r.regular,?_,small,by positivity,by unfold Walk.gap; positivity⟩
  intro U ok
  have ord := (r.dummy_room ok).1
  refine (r.regular ok).gap_band hz hb hc upper ?_ hl ?_
  · rw [Fintype.card_sum,Fintype.card_fin,padding,Nat.add_sub_of_le ord.le]
    exact (Nat.cast_le.mpr (card_le_univ U)).trans card
  · unfold edgeError at small
    linarith [show 0 < 10/b by positivity]

end RotaPacking.Main
