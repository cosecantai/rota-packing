module

public import RotaRectangular.Packing.MarkVariance

/-! Relative error of a renormalized active degree after conditioning on
the survival of a prescribed tuple of at most sqrt(d) allowed tokens. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

variable {Y Ω : Type*} [Fintype Ω] [DecidableEq Y] {P : Law Ω} {X : Ω → Finset Y}
  {q : ℝ} {D T S M : Finset Y}

def fluctuation (q : ℝ) (T M : Finset Y) :=
  (hits T M - T.card * q) * (T.card * q)⁻¹

theorem fluctuation_bound (low : 1/2 ≤ q) (live : T.Nonempty) (M : Finset Y) :
    |fluctuation q T M| ≤ 1 := by
  have tq : 0 < (T.card:ℝ) * q := mul_pos (by exact_mod_cast card_pos.mpr live) (by linarith)
  have nn : 0 ≤ hits T M := Nat.cast_nonneg _
  have le : hits T M ≤ (T.card:ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_left)
  rw [fluctuation,← div_eq_mul_inv,abs_div,abs_of_pos tq,div_le_one tq,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) T.card)]

theorem split_fluctuation (q : ℝ) (T : Finset Y) (ok : S ⊆ M) :
    hits T M - T.card * q = hits (T \ S) M - (T \ S).card * q + (T ∩ S).card * (1-q) := by
  have tc : ((T \ S).card:ℝ) + (T ∩ S).card = T.card := by
    exact_mod_cast card_sdiff_add_card_inter T S
  have eq : (T ∩ M) \ S = (T \ S) ∩ M := by ext; simp; tauto
  have e : hits (T \ S) M + (T ∩ S).card = hits T M := by
    have c := card_sdiff_add_card_inter (T ∩ M) S
    rw [eq,inter_assoc,inter_eq_right.mpr ok] at c
    unfold hits
    exact_mod_cast c
  linarith [congrArg (fun z => z * q) tc]

namespace Marks

theorem prescribed_counts (h : Marks P X (fun _ => q) D)
    (pos : 0 < q) (upper : q ≤ 1) (sub : S ⊆ D) (list : T ⊆ D)
    (small : (S.card:ℝ)^2 ≤ T.card) :
    let Q := P.cond (fun a => S ⊆ X a)
    let f := fun a => hits T (X a) - T.card * q
    |Q.mean f| ≤ S.card ∧ Q.mean (fun a => (f a)^2) ≤ 4 * T.card := by
  let Q := P.cond (fun a => S ⊆ X a)
  let f (a : Ω) := hits T (X a) - T.card * q
  let g (a : Ω) := hits (T \ S) (X a) - (T \ S).card * q
  let c : ℝ := (T ∩ S).card * (1-q)
  have c0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr upper)
  have cu : c ≤ S.card :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (show 1-q ≤ 1 by linarith)).trans
      (Nat.cast_le.mpr (card_le_card inter_subset_right))
  have hc := h.condition pos sub
  have ts : T \ S ⊆ D \ S := sdiff_subset_sdiff list Subset.rfl
  have mg : Q.mean g = 0 := by
    unfold g Q
    rw [Law.mean_sub,hc.expected ts,Law.mean_const,sub_self]
  have vg : Q.mean (fun a => (g a)^2) ≤ (T.card:ℝ) :=
    (hc.variance upper ts).trans (Nat.cast_le.mpr (card_le_card sdiff_subset))
  have eq (a : Ω) (ha : Q.w a ≠ 0) : f a = g a + c := by
    have mass : 0 < P.pr (fun a => S ⊆ X a) := by rw [h _ sub,prod_const]; positivity
    exact split_fluctuation q T (P.cond_support mass ha).1
  change |Q.mean f| ≤ S.card ∧ Q.mean (fun a => (f a)^2) ≤ 4 * T.card
  constructor
  · rw [Q.mean_congr eq,Q.mean_add,mg,Q.mean_const,zero_add,abs_of_nonneg c0]
    exact cu
  · have bound (a : Ω) (ha : Q.w a ≠ 0) : (f a)^2 ≤ 2 * (g a)^2 + 2*c^2 := by
      rw [eq a ha]
      linarith [sq_nonneg (g a-c)]
    refine (Q.mean_le bound).trans ?_
    rw [Q.mean_add,Q.mean_scale,Q.mean_const]
    linarith [(pow_le_pow_left₀ c0 cu 2).trans small]

theorem fluctuation_moments (h : Marks P X (fun _ => q) D)
    (low : 1/2 ≤ q) (upper : q ≤ 1) (sub : S ⊆ D) (list : T ⊆ D)
    (live : T.Nonempty) (small : (S.card:ℝ)^2 ≤ T.card) :
    let Q := P.cond (fun a => S ⊆ X a)
    let f := fun a => fluctuation q T (X a)
    |Q.mean f| ≤ 2 * S.card * (T.card:ℝ)⁻¹ ∧
      Q.mean (fun a => (f a)^2) ≤ 16 * (T.card:ℝ)⁻¹ := by
  let Q := P.cond (fun a => S ⊆ X a)
  let g (a : Ω) := hits T (X a) - T.card * q
  have qp : 0 < q := by linarith
  have tp : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr live
  obtain ⟨m,v⟩ := h.prescribed_counts qp upper sub list small
  change |Q.mean g| ≤ S.card at m
  change Q.mean (fun a => (g a)^2) ≤ 4 * T.card at v
  dsimp only [fluctuation]
  rw [Law.mean_mul,abs_mul,abs_of_pos (by positivity : 0 < ((T.card:ℝ)*q)⁻¹)]
  have bound : ((T.card:ℝ)*q)⁻¹ ≤ 2 * (T.card:ℝ)⁻¹ := by
    field_simp
    linarith
  constructor
  · exact (mul_le_mul m bound (by positivity) (by positivity)).trans_eq (by ring)
  · simp only [mul_pow,Law.mean_mul]
    refine (mul_le_mul v (pow_le_pow_left₀ (by positivity) bound 2) (by positivity)
      (by positivity)).trans_eq ?_
    field_simp
    ring

end Marks
end RotaPacking
