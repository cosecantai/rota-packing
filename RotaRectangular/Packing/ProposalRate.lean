module

public import RotaRectangular.Packing.Padded
public import RotaRectangular.Packing.PathWeights

/-! P16 for the law obtained by conditioning the matching on a local
active tuple and sampling a padded cell. The conditional history reveals
only the preceding draws in that cell. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Seq RotaPacking.Walk RotaRectangular.TraceBound

namespace RotaPacking.Padded

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d l h t : ℕ} {B J η w : ℝ} {F D : Finset E} {τ : E → Y}
  {L : Finset Y} {y : Y} {a : Path h (Option Y)}

def cell (hw : 0 < w) (s : Stochastic P) (D F : Finset E) (τ : E → Y) (L : Finset Y) :
    Law (Path h (Option Y)) :=
  ((matching s).cond (Frozen F τ)).bind (fun M => sample hw (L ∩ Walk.partners D M))

omit [Fintype E] [DecidableEq E] in
theorem put_seen (a : Path h (Option Y)) (ht : t < h) (y : Y) :
    seen (t+1) (put a t (some y)) = insert y (seen t a) := by
  have he : get (put a t (some y)) t = some y := by simp [get_put _ _ ht]
  have eq : seen t (put a t (some y)) = seen t a := by
    rw [← seen_past,take_put _ _ ht,seen_past]
  rw [seen_some he,eq]

omit [Fintype E] [DecidableEq E] in
theorem prefix_matches (hw : 0 < w) (D : Finset E) (L : Finset Y)
    (v : valid t a) (M : E ≃ Y) :
    prob (transition hw (L ∩ Walk.partners D M)) t a =
      bit (seen t a ⊆ L) * bit (seen t a ⊆ Walk.partners D M) *
        prefixTilt w D L (seen t a).card M := by
  rw [prefix_prob hw _ v,show (seen t a).card = t from v,
    show (seen t a ⊆ L ∩ Walk.partners D M) = (seen t a ⊆ L ∧ seen t a ⊆ Walk.partners D M) from
      propext subset_inter_iff,bit_and]
  rfl

theorem scaled_prefix (hw : 0 < w) (s : Stochastic P) (D F : Finset E)
    (τ : E → Y) (L : Finset Y) (ht : t ≤ h) (v : valid t a) :
    totalWeight P (fun _ => 1) * (matching s).pr (Frozen F τ) *
        (cell hw s D F τ L).weight (fiber (take t) a) =
      bit (seen t a ⊆ L) *
        part P (prefixTilt w D L (seen t a).card) (observed D F τ (seen t a)) := by
  have pos := s.total_pos (f := fun _ => 1) (fun _ => one_pos)
  rw [cell,Law.weight_bind,mul_assoc,Law.cond_mean,Law.mean,part,mul_sum,mul_sum]
  refine sum_congr rfl fun M _ => ?_
  dsimp only [sample]
  rw [prefix_mass _ ht,prefix_matches hw D L v,observed,bit_and]
  change totalWeight P (fun _ => 1) *
    (matchingWeight P M * 1 / totalWeight P (fun _ => 1) * _) = _
  field_simp

theorem zero_branch (hw : 0 < w) (s : Stochastic P) (D F : Finset E)
    (τ : E → Y) (L : Finset Y) (ht : t < h) (bad : ¬valid t a ∨ y ∈ seen t a) :
    (cell hw s D F τ L).weight (fiber (take (t+1)) (put a t (some y))) = 0 := by
  rw [cell,Law.weight_bind]
  refine Eq.trans ?_ (((matching s).cond (Frozen F τ)).mean_const 0)
  apply congrArg
  funext M
  rw [sample,path_step _ ht]
  by_cases hv : valid t a
  · have hy := bad.resolve_left (not_not.mpr hv)
    rw [step_value _ _ hv,bit_no (fun hy' => (mem_sdiff.mp hy').2 hy),zero_mul,mul_zero]
  · rw [step_stop _ _ hv,mul_zero]

theorem proposal_cap (r : Regular P B J) (band : Band B J η l d)
    (hw : 0 < w) (short : (h : ℝ) * (d+2 : ℝ) ≤ w)
    (size : F.card + h ≤ l) (sep : Disjoint D F) (τ : E → Y) (L : Finset Y)
    (pos : 0 < (matching r.toStochastic).pr (Frozen F τ))
    (ht : t < h) (a : Path h (Option Y)) (y : Y) :
    (cell hw r.toStochastic D F τ L).localPr (fiber (take t) a) (fun b => get b t = some y) ≤
      (9 * (∑ x ∈ D, P x y) / w) *
        (cell hw r.toStochastic D F τ L).weight (fiber (take t) a) := by
  rw [branch_weight _ ht]
  have nn : 0 ≤ (9 * (∑ x ∈ D, P x y) / w) :=
    div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => r.nn _ _)) hw.le
  by_cases ok : valid t a ∧ y ∉ seen t a
  · have sz : (seen t a).card = t := ok.1
    have v : valid (t+1) (put a t (some y)) := by
      rw [valid,put_seen _ ht,card_insert_of_notMem ok.2,sz]
    apply le_of_mul_le_mul_left _ (mul_pos (r.toStochastic.total_pos
      (f := fun _ => 1) (fun _ => one_pos)) pos)
    rw [scaled_prefix hw _ _ _ _ _ ht v,mul_left_comm _ (9 * _ / w),
      scaled_prefix hw _ _ _ _ _ ht.le ok.1,put_seen _ ht]
    have sh : ((seen t a).card : ℝ) * (d+2 : ℝ) ≤ w := by
      rw [sz]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.le) (by positivity)).trans short
    have cap := prefix_cap r band hw sh (by omega : F.card + (seen t a).card ≤ l)
      sep τ L ok.2
    rw [mul_left_comm (9 * _ / w)]
    exact mul_le_mul (bit_mono (fun hh => (subset_insert y (seen t a)).trans hh)) cap
      (part_nn r.nn (prefix_nonneg hw _ _ _) _) (bit_nn _)
  · rw [zero_branch hw _ _ _ _ _ ht (by tauto)]
    exact mul_nonneg nn (Law.weight_nn _ _)

end RotaPacking.Padded
