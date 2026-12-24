module
public import RotaRectangular.Steps

/-!
# Compression charges

For each value surviving closure, choose a coordinate in the threshold
set that was not already spanned strictly above the value. This one
choice handles simultaneous jumps of both terms in the compression
formula. Only one witness per original level, at its largest charged
scale, is used in the rank estimate.
-/
@[expose] public section
noncomputable section
open Finset RotaAllocation MeasureTheory
namespace RotaRectangular
variable {E : Type*} [DecidableEq E] [Fintype E]
variable {ρ : Finset E → ℕ} {x c : E → ℝ}

namespace Charge

/-- A level strictly above zero of a closed profile comes from a coordinate
still independent of the strictly higher coordinates. -/
theorem jump (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    (w : E → ℝ) (e : E) {b : ℝ} (hb : 0 < b) (he : closeProfile ρ w e = b) :
    ∃ i, w i = b ∧ i ∉ cl ρ (above w b) := by
  have hmem : e ∈ cl ρ (cut w b) := by
    rw [← close_cut hl h0 _ hb,mem_cut,he]
  have hnot : e ∉ cl ρ (above w b) := by
    by_cases h : (above w b).Nonempty
    · obtain ⟨u,hu,eq⟩ := above_eq_cut h
      rw [eq,← close_cut hl h0 _ (hb.trans hu), mem_cut,he]
      exact hu.not_ge
    simp [not_nonempty_iff_eq_empty.mp h,cl_empty hl h0]
  by_contra! no
  have hsub : cut w b ⊆ cl ρ (above w b) := by
    intro i hi
    rcases (mem_cut.mp hi).eq_or_lt with h|h
    · exact no i h.symm
    exact cl_contains _ _ (mem_above.mpr h)
  have hm := cl_mono hl hsub hmem
  rw [cl_idem hl] at hm
  exact hnot hm

def Plus (x c : E → ℝ) (s t : ℝ) : Prop :=
  ∃ e, x e = t ∧ t + s ≤ c e

def Minus (ρ : Finset E → ℕ) (x c : E → ℝ) (s t : ℝ) : Prop :=
  s < t ∧ ∃ e, x e = t ∧ e ∉ cl ρ (above (shift x c s) (t - s))

def Charged (ρ : Finset E → ℕ) (x c : E → ℝ) (s t : ℝ) : Prop :=
  Plus x c s t ∨ Minus ρ x c s t

theorem represent (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    (hx : FlatProfile ρ x) (c : E → ℝ) {s : ℝ} (hs0 : 0 < s) (e : E) :
    let b := compress ρ x c s e;
    b = 0 ∨ b = s ∨ b ∈ levels c ∨
      ∃ t ∈ levels x, Charged ρ x c s t ∧ (b = t - s ∨ b = t + s) := by
  let b := compress ρ x c s e;
  change b = 0 ∨ _
  rcases ((close_flat hl h0 (shift x c s)).1 e).eq_or_lt with hb|hb
  · exact Or.inl hb.symm
  obtain ⟨i,hi,hout⟩ := jump hl h0 (shift x c s) e (b := b) hb rfl
  rw [shift,max_def] at hi
  split at hi
  · rename_i h
    rw [min_def] at hi
    split at hi
    · exact Or.inr (Or.inr (Or.inl (mem_levels.mpr ⟨hb,i,hi⟩)))
    · rename_i h'
      rcases (hx.1 i).eq_or_lt with hx0|hx0
      · exact Or.inr (Or.inl (by change b = s; rw [← hi,← hx0,zero_add]))
      · exact Or.inr (Or.inr (Or.inr ⟨_,mem_levels.mpr ⟨hx0,i,rfl⟩,
          Or.inl ⟨i,rfl,(lt_of_not_ge h').le⟩,Or.inr hi.symm⟩))
  · have hs : s < x i := by
      have hb' : 0 < b := hb
      linarith
    have hxpos := hs0.trans hs
    exact Or.inr (Or.inr (Or.inr ⟨_,mem_levels.mpr ⟨hxpos,i,rfl⟩,
      Or.inr ⟨hs,i,rfl,by rw [hi];exact hout⟩,Or.inl hi.symm⟩))

/-- Add the highest witness first, so it is in the higher set for
every remaining witness. -/
theorem count (hl : RankLaw ρ) (x : E → ℝ) (S T : Finset E)
    (B : Finset ℝ) (hsub : S ⊆ T)
    (h : ∀ t ∈ B, ∃ e ∈ T, x e = t ∧ e ∉ cl ρ (above x t ∪ S)) :
    ρ S + B.card ≤ ρ T := by
  induction B using Finset.induction_on_max generalizing S with
  | empty => simpa using hl.mono hsub
  | insert t B ht ih =>
    obtain ⟨e,he,hx,hout⟩ := h t (mem_insert_self ..)
    have hinc : ρ S < ρ (insert e S) := by
      refine (hl.mono (subset_insert _ _)).lt_of_ne ?_
      intro heq
      exact hout (cl_mono hl subset_union_right (mem_cl.mpr heq.symm))
    have h' : ρ (insert e S) + B.card ≤ ρ T := by
      apply ih (insert e S) (insert_subset he hsub)
      intro u hu
      obtain ⟨i,hi,heq,hno⟩ := h u (mem_insert_of_mem hu)
      refine ⟨i,hi,heq,fun hmem => hno (cl_mono hl ?_ hmem)⟩
      have he' : e ∈ above x u := mem_above.mpr (hx ▸ ht u hu)
      exact union_subset subset_union_left
        (insert_subset (mem_union_left _ he') subset_union_right)
    rw [card_insert_of_notMem (show t ∉ B from fun h => (ht t h).false)]
    omega


/-- Integrating the coverage count of half-open intervals recovers the
sum of their lengths, including intervals of length zero. -/
theorem sum_lengths (hl : RankLaw ρ) (x c : E → ℝ) (lo hi : ℝ → ℝ)
    (hlo : ∀ t ∈ levels x, 0 ≤ lo t) (hlen : ∀ t ∈ levels x, lo t ≤ hi t)
    (bound : ∀ u : ℝ, 0 < u →
      let Q := (levels x).filter fun t => u ∈ Set.Ioc (lo t) (hi t)
      Q.card + 2 * ρ (cut x u ∩ cut c u) ≤ ρ (cut x u) + ρ (cut c u)) :
    (∑ t ∈ levels x, (hi t - lo t)) ≤ discrepancy ρ x c := by
  let f (t : ℝ) := (Set.Ioc (lo t) (hi t)).indicator (fun _ => (1:ℝ))
  have hf (t : ℝ) (_ : t ∈ levels x) :
      Integrable (f t) (volume.restrict (Set.Ioi 0)) := by
    unfold f
    rw [← IntegrableOn,integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet]
    exact integrableOn_const (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt
      measure_Ioc_lt_top))
  have hfi (t : ℝ) (ht : t ∈ levels x) :
      hi t - lo t = ∫ u in Set.Ioi (0:ℝ), f t u := by
    have hsub : Set.Ioc (lo t) (hi t) ⊆ Set.Ioi 0 :=
      fun _ hu => (hlo t ht).trans_lt hu.1
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      setIntegral_const,Real.volume_real_Ioc_of_le (hlen t ht),smul_eq_mul,mul_one]
  rw [sum_congr rfl hfi,← integral_finsetSum _ hf]
  refine setIntegral_mono_on (integrable_finsetSum _ hf)
    (integrable_discrepancy hl x c) measurableSet_Ioi ?_
  intro u hu
  have h := bound u hu
  dsimp only at h
  rw [le_sub_iff_add_le]
  have count_eq : ∑ t ∈ levels x, f t u =
      (((levels x).filter fun t => u ∈ Set.Ioc (lo t) (hi t)).card : ℝ) := by
    simp [f,Set.indicator]
  rw [count_eq]
  exact_mod_cast h

open scoped Classical

/-- For each level retained at the maximum scale, give priority to
the plus sign when both kinds of witnesses are available. -/
theorem budget (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    (hx : FlatProfile ρ x) (c : E → ℝ) (w : ℝ → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hwit : ∀ t, 0 < w t → Charged ρ x c (w t) t) :
    ∑ t ∈ levels x, w t ≤ discrepancy ρ x c := by
  let lo (t : ℝ) := if Plus x c (w t) t then t else t - w t
  let hi (t : ℝ) := lo t + w t
  have hlo (t : ℝ) (ht : t ∈ levels x) : 0 ≤ lo t := by
    have hpos := (mem_levels.mp ht).1
    unfold lo
    split
    · exact hpos.le
    · rename_i hn
      rcases (hw t).eq_or_lt with h|h
      · linarith
      exact sub_nonneg.mpr ((hwit t h).resolve_left hn).1.le
  have hlen (t : ℝ) (_ : t ∈ levels x) : lo t ≤ hi t := le_add_of_nonneg_right (hw t)
  have heq (t : ℝ) : hi t - lo t = w t := by unfold hi; ring
  rw [← sum_congr (s₁ := levels x) rfl (fun t _ => heq t)]
  apply sum_lengths hl x c lo hi hlo hlen
  intro u _
  let Q := (levels x).filter fun t => u ∈ Set.Ioc (lo t) (hi t)
  let D := cut x u ∩ cut c u
  have hw' (t : ℝ) (ht : t ∈ Q) : 0 < w t := by
    have h := (mem_filter.mp ht).2
    exact pos_of_lt_add_right (h.1.trans_le h.2)
  have hp : ρ D + (Q.filter (fun t => t < u)).card ≤ ρ (cut c u) := by
    apply count hl x D _ _ inter_subset_right
    intro t ht
    obtain ⟨htQ,htu⟩ := mem_filter.mp ht
    obtain ⟨ht',hlo',hhi⟩ := mem_filter.mp htQ
    have hplus : Plus x c (w t) t := by
      by_contra hn
      simp [hi,lo,hn] at hhi
      exact htu.not_ge hhi
    simp only [hi,lo,ite_eq_left hplus] at hhi
    obtain ⟨e,he,hce⟩ := hplus
    refine ⟨e,mem_cut.mpr (hhi.trans hce),he,?_⟩
    have hsub : D ⊆ above x t := fun i hm =>
      mem_above.mpr (htu.trans_le (mem_cut.mp (mem_inter.mp hm).1))
    rw [union_eq_left.mpr hsub,above_flat hl h0 hx (mem_levels.mp ht').1.le,mem_above,he]
    exact lt_irrefl _
  have hm : ρ D + (Q.filter (fun t => ¬ t < u)).card ≤ ρ (cut x u) := by
    apply count hl x D _ _ inter_subset_left
    intro t ht
    obtain ⟨htQ,htu⟩ := mem_filter.mp ht
    obtain ⟨_,hlo',_⟩ := mem_filter.mp htQ
    have hnot : ¬ Plus x c (w t) t := fun h => htu (by simpa [lo,h] using hlo')
    simp only [lo,ite_eq_right hnot] at hlo'
    obtain ⟨_,e,he,hout⟩ := (hwit t (hw' t htQ)).resolve_left hnot
    refine ⟨e,mem_cut.mpr (by rw [he]; exact le_of_not_gt htu),he,?_⟩
    intro bad
    apply hout
    refine cl_mono hl ?_ bad
    intro i hi
    rw [mem_above,shift]
    rcases mem_union.mp hi with hi|hi
    · exact lt_of_lt_of_le (sub_lt_sub_right (mem_above.mp hi) _) (le_max_left ..)
    · obtain ⟨hix,hic⟩ := mem_inter.mp hi
      refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right ..)
      · exact hlo'.trans_le (mem_cut.mp hic)
      · exact hlo'.trans_le ((mem_cut.mp hix).trans (le_add_of_nonneg_right (hw t)))
  have he := card_filter_add_card_filter_not (s := Q) (fun t => t < u)
  change Q.card + 2 * ρ D ≤ _
  omega

end Charge

/-- Lemma 5.1. The charges need only bound the cost of the levels used
in the expressions, so it is safe to include every eligible witness. -/
theorem compression (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    {x c : E → ℝ} (hx : FlatProfile ρ x) (_hc : FlatProfile ρ c) (S : Finset ℝ) :
    ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧ (∑ t ∈ levels x, w t) ≤ discrepancy ρ x c ∧
      ∀ s ∈ S, 0 < s → ∀ e, let b := compress ρ x c s e;
                              b = 0 ∨ b = s ∨ b ∈ levels c ∨
                                ∃ t ∈ levels x, s ≤ w t ∧ (b = t - s ∨ b = t + s) := by
  classical
  let eligible (t : ℝ) := insert 0 (S.filter fun s => Charge.Charged ρ x c s t)
  have ne (t : ℝ) : (eligible t).Nonempty := ⟨0,mem_insert_self ..⟩
  let w (t : ℝ) := (eligible t).max' (ne t)
  have hw (t : ℝ) : 0 ≤ w t := le_max' _ _ (mem_insert_self ..)
  refine ⟨w,hw,Charge.budget hl h0 hx c w hw ?_,?_⟩
  · intro t ht
    have hm : w t ∈ eligible t := max'_mem _ _
    exact (mem_filter.mp ((mem_insert.mp hm).resolve_left ht.ne')).2
  · intro s hs hs' e
    rcases Charge.represent hl h0 hx c hs' e with h|h|h|⟨t,ht,hch,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨t,ht,
        le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hs,hch⟩)),h⟩))

end RotaRectangular
