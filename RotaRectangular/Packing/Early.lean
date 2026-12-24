module

public import RotaRectangular.Packing.Margins

/-! The early tests are stated before the late matching is chosen.
The large-group witnesses need only be monitored in the restriction to
the original live lists. The small-group rank condition is stated after
contracting every proposal and persists on contraction of a subset. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I J C : Type*} [DecidableEq E] [Fintype E] [Fintype I]
  {σ : Finset E → ℕ} {A : I → Finset E} {g : C → Guard J E}
  {j : J} {Y P D : Finset E} {k cut R : ℕ}

omit [Fintype E] [Fintype I] in
theorem Stable.after_subset (law : RankLaw σ) (sub : Y ⊆ P)
    (h : Stable (residual σ P) A k cut) : Stable (residual σ Y) A k cut :=
  fun S hs U hu count => (h S hs U hu count).trans (residual_anti law sub U)

/-- A flat in the restriction to D, including the possibility of loops. -/
def RelFlat (σ : Finset E → ℕ) (D F : Finset E) :=
  F ⊆ D ∧ ∀ e ∈ D, σ (insert e F) = σ F → e ∈ F

theorem restrict_flat (law : RankLaw σ) (D U : Finset E) :
    RelFlat σ D (D ∩ closure σ U) := by
  refine ⟨inter_subset_left, fun e he tight => mem_inter.mpr ⟨he,?_⟩⟩
  exact flat_closure law U _ (span_mono law tight inter_subset_right)

/-- The original large-group condition. The margin is measured using
the codimension R - rank(F) before transferring to the contraction. -/
def LargeTests (σ : Finset E → ℕ) (D : Finset E) (R : ℕ)
    (A : I → Finset E) (g : C → Guard J E) (j : J) (k cut : ℕ) :=
  ∀ S : Finset I, cut < S.card → ∀ F, RelFlat σ D F →
    Fintype.card I < S.card + (R - σ F) →
    ∃ c, (g c).owner = j ∧ (g c).watch ⊆ S.biUnion A \ F ∧
      (g c).limit + ((k * (R - σ F) : ℕ) : ℝ) ≤ (g c).watch.card

theorem large_after_contraction (law : RankLaw σ) (sub : ∀ i, A i ⊆ D)
    (rk : R = Fintype.card I + σ Y)
    (large : LargeTests σ D R A g j k cut) :
    Witnessed (residual σ Y) A g j k cut := by
  intro S big T lt
  let F := D ∩ closure σ (Y ∪ T)
  have le : σ F ≤ σ (Y ∪ T) :=
    (law.mono inter_subset_right).trans_eq (rank_closure law _)
  have eq := residual_eq law Y T
  have bound := card_le_univ S
  obtain ⟨c,hc,watch,room⟩ := large S big F (restrict_flat law D _) (by omega)
  refine ⟨c,hc,?_,le_trans (add_le_add_right ?_ _) room⟩
  · intro e he
    obtain ⟨hb,hf⟩ := mem_sdiff.mp (watch he)
    refine mem_sdiff.mpr ⟨hb,fun ht => hf (mem_inter.mpr ⟨?_,
      subset_closure _ _ (mem_union.mpr (Or.inr ht))⟩)⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    exact sub i hi
  · exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by omega))

theorem enough_late (law : RankLaw σ) (sub : ∀ i, A i ⊆ D)
    (rk : R = Fintype.card I + σ Y) (inc : Y ⊆ P)
    (lists : Lists A g j k) (small : Stable (residual σ P) A k cut)
    (large : LargeTests σ D R A g j k cut)
    (X : Finset E) (safe : ∀ c, (g c).owner = j → hits (g c).watch X < (g c).limit) :
    Enough (residual σ Y) (available A X) k :=
  enough_after_deletion (residual_law law Y) lists (Stable.after_subset law inc small)
    (large_after_contraction law sub rk large) safe

section Simultaneous

variable [DecidableEq J] [Fintype J] [Fintype C]
  {Rows : J → Type*} [(j : J) → Fintype (Rows j)]
  {N : J → Finset E → ℕ} {L : (j : J) → Rows j → Finset E}
  {live props taken : J → Finset E} {rank cutoff : J → ℕ} {t : ℝ} {d : ℕ}

/-- The conditions on the marked lists before any late matching is
fixed. They suffice uniformly over all admissible late choices. -/
structure Early (N : J → Finset E → ℕ) (L : (j : J) → Rows j → Finset E)
    (live props : J → Finset E) (rank cutoff : J → ℕ) (g : C → Guard J E)
    (k d : ℕ) (t : ℝ) : Prop where
  laws : ∀ j, RankLaw (N j)
  top : ∀ j U, N j U ≤ rank j
  sep : ∀ j, Separated (L j)
  sub : ∀ j i, L j i ⊆ live j
  lists : ∀ j, Lists (L j) g j k
  small : ∀ j, Stable (residual (N j) (props j)) (L j) k (cutoff j)
  large : ∀ j, LargeTests (N j) (live j) (rank j) (L j) g j k (cutoff j)
  pos : 0 < t
  copies : 0 < k
  watch : ∀ c, (g c).watch ⊆ allTokens L (g c).owner
  pair : ∀ j l, j ≠ l → t * hits (allTokens L j) (allTokens L l) ≤ 1
  freq : ∀ e, frequency (allTokens L) e ≤ d
  budget : ∀ c, 4 * (d : ℝ) * (g c).watch.card ≤ k * (g c).limit
  total : (∑ c, Real.exp (-(t * (g c).limit) / 2)) < 1

/-- Once one independent late set has been selected in each column,
all early holes can be filled together. Only the rank and inclusion
of the late set are relevant. -/
theorem finish_early (h : Early N L live props rank cutoff g k d t)
    (inc : ∀ j, taken j ⊆ props j)
    (rk : ∀ j, rank j = Fintype.card (Rows j) + N j (taken j)) :
    ∃ Q : J → Finset E,
      (∀ j, Rep (residual (N j) (taken j)) (L j) (Q j)) ∧
      ∀ j l, j ≠ l → Disjoint (Q j) (Q l) := by
  have p : Protected (fun j => residual (N j) (taken j)) L g k t := by
    refine ⟨fun j => residual_law (h.laws j) _,h.sep,fun j U => ?_,
      h.pos,h.copies,fun c j hn => ?_,fun j => ?_⟩
    · have := residual_eq (h.laws j) (taken j) U
      have := h.top j (taken j ∪ U)
      have := rk j
      omega
    · have le : hits (g c).watch (allTokens L j) ≤
          hits (allTokens L (g c).owner) (allTokens L j) :=
        Nat.cast_le.mpr (card_le_card (inter_subset_inter (h.watch c) Subset.rfl))
      exact (mul_le_mul_of_nonneg_left le h.pos.le).trans (h.pair _ _ hn)
    · exact enough_late (h.laws j) (h.sub j) (rk j) (inc j)
        (h.lists j) (h.small j) (h.large j)
  exact sequential_of_frequency p h.freq h.budget h.total

end Simultaneous
end RotaPacking
