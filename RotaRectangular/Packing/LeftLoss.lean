module

public import RotaRectangular.Packing.Prefix
public import RotaRectangular.Packing.Moment

/-! The one-hole loss bound in Section 9.1. The set of removed tokens
is fixed before the row matching, and the active local tuple may be frozen. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d l t : ℕ} {B J η u a : ℝ} {F D : Finset E} {τ : E → Y}
  {S A : Finset Y}

theorem partner_step (r : Regular P B J) (band : Band B J η l d)
    (size : F.card + S.card ≤ l) (sep : Disjoint D F) (τ : E → Y)
    {y : Y} (fresh : y ∉ S) :
    (matching r.toStochastic).pr (observed D F τ (insert y S)) ≤
      9 * (∑ x ∈ D, P x y) * (matching r.toStochastic).pr (observed D F τ S) := by
  rw [matching_pr,matching_pr,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (partner_cap r band (fun _ => zero_le_one) (fun _ _ _ => by norm_num) size sep τ fresh)
    (r.toStochastic.total_pos (fun _ => one_pos)).le

theorem partner_set (r : Regular P B J) (band : Band B J η l d)
    (size : F.card + S.card ≤ l + 1) (sep : Disjoint D F) (τ : E → Y)
    (mass : ∀ y ∈ S, ∑ x ∈ D, P x y ≤ u) :
    (matching r.toStochastic).pr (observed D F τ S) ≤
      (9*u)^S.card * (matching r.toStochastic).pr (Frozen F τ) := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : observed D F τ ∅ = Frozen F τ := by funext M; simp [observed]
    simp [eq]
  | @insert y S ne ih =>
    rw [card_insert_of_notMem ne] at size ⊢
    have le := mass y (mem_insert_self ..)
    have nn := sum_nonneg (s:=D) (fun x _ => r.nn x y)
    rw [pow_succ',mul_assoc]
    exact (partner_step r band (by omega) sep τ ne).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left le (by norm_num))
        (ih (by omega) (fun z hz => mass z (mem_insert_of_mem hz)))
        (Law.pr_nn _ _) (mul_nonneg (by norm_num) (nn.trans le)))

theorem conditional_partners (r : Regular P B J) (band : Band B J η l d)
    (size : F.card + S.card ≤ l + 1) (sep : Disjoint D F)
    (pos : 0 < (matching r.toStochastic).pr (Frozen F τ))
    (mass : ∀ y ∈ S, ∑ x ∈ D, P x y ≤ u) :
    ((matching r.toStochastic).cond (Frozen F τ)).pr (fun M => S ⊆ partners D M) ≤
      (9*u)^S.card := by
  apply le_of_mul_le_mul_left _ pos
  rw [Law.cond_pr,mul_comm]
  exact partner_set r band size sep τ mass

theorem removed_tail (r : Regular P B J) (band : Band B J η l d)
    (size : F.card + t ≤ l + 1) (sep : Disjoint D F)
    (pos : 0 < (matching r.toStochastic).pr (Frozen F τ))
    (mass : ∀ y ∈ A, ∑ x ∈ D, P x y ≤ u) (nu : 0 ≤ u) (pa : 0 < a) :
    ((matching r.toStochastic).cond (Frozen F τ)).pr
        (fun M => a + t ≤ hits A (partners D M)) ≤
      (A.card * (9*u) / a)^t := by
  apply Tuples.fixed_tail (L:=fun M => A ∩ partners D M) pa (by positivity)
  · exact fun _ _ h => ⟨inter_subset_left,h⟩
  · intro S sub eq
    rw [← eq] at size ⊢
    refine (Law.pr_mono _ ?_).trans (conditional_partners r band size sep pos
      (fun y hy => mass y (sub hy)))
    exact fun _ h => h.2.trans inter_subset_right

end RotaPacking.Walk
