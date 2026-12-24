module

public import RotaRectangular.Packing.PathBound
public import RotaRectangular.Packing.ProposalRate

/-! Designated tests at distinct times of a finite replay. Within one
padded sample a target can depend on the previous draws of that cell. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular.TraceBound

namespace RotaPacking

namespace Seq

variable {I A : Type*} [Inhabited A] [DecidableEq A] [Fintype A] [Fintype I]
  {n : ℕ} {K : Kernel n A} {g : I → Fin n} {p : I → ℝ}

theorem designated (times : Function.Injective g) (nn : ∀ i, 0 ≤ p i)
    (E : I → Path n A → A → Prop)
    (rate : ∀ i a, (law K).w a ≠ 0 →
      (K (g i) (take (g i) a)).pr (E i (take (g i) a)) ≤ p i) :
    (law K).pr (fun a => ∀ i, E i (take (g i) a) (get a (g i))) ≤ ∏ i, p i := by
  classical
  let F (t : ℕ) (a : Path n A) (x : A) :=
    ∏ i, if (g i).val = t then bit (E i a x) else 1
  let C (t : ℕ) := ∏ i, if (g i).val = t then p i else 1
  have fn (t a x) : 0 ≤ F t a x := prod_nonneg fun _ _ => by split; exact bit_nn _; norm_num
  have cn (t) (_ : t < n) : 0 ≤ C t := prod_nonneg fun i _ => by split; exact nn i; norm_num
  have step (t) (_ : t < n) (a) (ha : (law K).w a ≠ 0) :
      (K t (take t a)).mean (F t (take t a)) ≤ C t := by
    by_cases hit : ∃ i, (g i).val = t
    · obtain ⟨i,rfl⟩ := hit
      have eq (j) : (g j).val = (g i).val ↔ j = i :=
        ⟨fun h => times (Fin.ext h),congrArg (fun x => (g x).val)⟩
      have f : F (g i) (take (g i) a) = fun x => bit (E i (take (g i) a) x) := by
        funext x
        simp [F,eq]
      rw [f]
      simpa [C,eq,Law.pr] using rate i a ha
    · push Not at hit
      simp [F,C,hit]
  have up := payoff_bound K F C fn cn step le_rfl
  have eq : (∏ t ∈ range n, C t) = ∏ i, p i := by
    unfold C
    rw [prod_comm]
    exact prod_congr rfl fun i _ => by simp
  rw [eq] at up
  refine le_trans ?_ up
  apply Law.mean_mono
  intro a
  by_cases h : ∀ i, E i (take (g i) a) (get a (g i))
  · rw [bit_yes h]
    apply le_of_eq
    symm
    refine prod_eq_one fun t _ => prod_eq_one fun i _ => ?_
    by_cases e : (g i).val = t
    · subst t; simp [h]
    · simp [e]
  · rw [bit_no h]
    exact prod_nonneg (fun _ _ => fn _ _ _)

end Seq

namespace Padded

open RotaPacking.Seq Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d l h : ℕ} {B J η w u : ℝ} {F D : Finset E} {τ : E → Y}

theorem target_rate (r : Regular P B J) (band : Band B J η l d)
    (hw : 0 < w) (short : (h : ℝ) * (d+2 : ℝ) ≤ w)
    (size : F.card + h ≤ l) (sep : Disjoint D F) (τ : E → Y) (L : Finset Y)
    (pos : 0 < (matching r.toStochastic).pr (Frozen F τ))
    (mass : ∀ y, ∑ x ∈ D, P x y ≤ u)
    (target : ℕ → Path h (Option Y) → Y) {t : ℕ} (ht : t < h) :
    (cell hw r.toStochastic D F τ L).pr
      (fun a => get a t = some (target t (take t a))) ≤ 9 * u / w := by
  let Q : Law (Path h (Option Y)) := cell hw r.toStochastic D F τ L
  refine le_trans ?_ (le_of_eq (Q.mean_const (9*u/w)))
  apply sum_le_of_fiber (take t)
  intro a
  let S := fiber (take t) a
  let y := target t (take t a)
  have eq : (∑ b ∈ S, Q.w b * bit (get b t = some (target t (take t b)))) =
      Q.localPr S (fun b => get b t = some y) := by
    exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
  refine eq.trans_le ((proposal_cap r band hw short size sep τ L pos ht a y).trans ?_)
  rw [← sum_mul,mul_comm _ (9*u/w)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mass _) (by norm_num)) hw.le)
    (Q.weight_nn S)

theorem any_target (r : Regular P B J) (band : Band B J η l d)
    (hw : 0 < w) (short : (h : ℝ) * (d+2 : ℝ) ≤ w)
    (size : F.card + h ≤ l) (sep : Disjoint D F) (τ : E → Y) (L : Finset Y)
    (pos : 0 < (matching r.toStochastic).pr (Frozen F τ))
    (mass : ∀ y, ∑ x ∈ D, P x y ≤ u)
    (target : ℕ → Path h (Option Y) → Y) :
    (cell hw r.toStochastic D F τ L).pr
      (fun a => ∃ t < h, get a t = some (target t (take t a))) ≤ h * (9*u/w) := by
  have each {t : ℕ} (ht : t < h) := target_rate r band hw short size sep τ L pos mass target ht
  refine (Law.union_bound _ (range h)
    (fun t a => get a t = some (target t (take t a))) ?_).trans ?_
  · exact fun _ ⟨t,ht,e⟩ => ⟨t,mem_range.mpr ht,e⟩
  · simpa using sum_le_sum (s:=range h) (fun _ ht => each (mem_range.mp ht))

end Padded
end RotaPacking
