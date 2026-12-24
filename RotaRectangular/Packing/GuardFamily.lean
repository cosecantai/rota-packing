module

public import RotaRectangular.Packing.Witnesses

/-! Build all guards from the original live bases and the marked lists.
The budgets are numerical and independent of the draws in the final stage. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E J : Type*} [DecidableEq E] [Fintype E] [DecidableEq J] [Fintype J]
  {I : J → Type*} [(j : J) → Fintype (I j)] [(j : J) → DecidableEq (I j)]
  {N : J → Finset E → ℕ} {L : (j : J) → I j → Finset E}
  {D P : J → Finset E} {Z : Finset E} {R cut : J → ℕ}
  {μ t : ℝ} {k d : ℕ}

def markedRows (L : (j : J) → I j → Finset E) (Z : Finset E) :=
  fun j => thin (L j) Z

/-- These are the simultaneous properties of marks and live lists used
by the final allocation, before any late matching has been chosen. -/
structure Ready (N : J → Finset E → ℕ) (L : (j : J) → I j → Finset E)
    (D P : J → Finset E) (Z : Finset E) (R cut : J → ℕ) (μ t : ℝ) (k d : ℕ) : Prop where
  orig : ∀ j, LiveFamily (N j) (D j) (R j) (L j)
  top : ∀ j U, N j U ≤ R j
  good : ∀ j, Marked (N j) (D j) (L j) Z (R j) k (cut j) μ
  stable : ∀ j, Stable (residual (N j) (P j)) (markedRows L Z j) k (cut j)
  pos : 0 < t
  copies : 0 < k
  enough : 10 * (k : ℝ) ≤ μ
  payLists : 8 * (d : ℝ) * μ ≤ k * (k : ℝ)
  paySets : 8 * d ≤ k
  pair : ∀ j l, j ≠ l → t * hits (allTokens (markedRows L Z) j)
    (allTokens (markedRows L Z) l) ≤ 1
  freq : ∀ e, frequency (allTokens (markedRows L Z)) e ≤ d
  sum : (∑ j, guardCost (Fintype.card (I j)) (D j).card (R j) k μ t) < 1

omit [DecidableEq J] in
theorem Ready.guards (h : Ready N L D P Z R cut μ t k d) :
    ∃ count : ℕ, ∃ g : Fin count → Guard J E,
      Early N (markedRows L Z) D P R cut g k d t := by
  classical
  let C := Σ j, Monitor (N j) (D j) (R j) (cut j) (L j)
  let f (a : C) := monitor (N a.1) (D a.1) (R a.1) (cut a.1) (L a.1) Z k a.1 a.2
  let e := Fintype.equivFin C
  let g (c : Fin (Fintype.card C)) := f (e.symm c)
  have embed (j : J) (a : Monitor (N j) (D j) (R j) (cut j) (L j)) :
      ∃ c, g c = monitor (N j) (D j) (R j) (cut j) (L j) Z k j a :=
    ⟨e ⟨j,a⟩,congrArg f (e.symm_apply_apply ⟨j,a⟩)⟩
  refine ⟨_,g,fun j => (h.orig j).law,h.top,?_,?_,fun j => monitor_lists (embed j),
    h.stable,fun j => (h.good j).witnesses (h.orig j) h.enough (embed j),
    h.pos,h.copies,?_,h.pair,h.freq,?_,?_⟩
  · intro j i l hn
    exact ((h.orig j).sep i l hn).mono inter_subset_left inter_subset_left
  · intro j i
    exact inter_subset_left.trans ((h.orig j).sub i)
  · intro c
    unfold g f
    rw [monitor_owner]
    exact monitor_sub _
  · intro c
    exact (h.good (e.symm c).1).charge h.payLists h.paySets _ _
  · have total : ∑ c, Real.exp (-(t * (g c).limit) / 2) =
        ∑ a, Real.exp (-(t * (f a).limit) / 2) :=
      e.symm.sum_comp (fun a => Real.exp (-(t * (f a).limit) / 2))
    rw [total,Fintype.sum_sigma]
    exact lt_of_le_of_lt (sum_le_sum (fun j _ => (h.good j).cost (h.orig j) h.pos j)) h.sum

theorem Ready.complete (h : Ready N L D P Z R cut μ t k d)
    {Y : J → Finset E} (sub : ∀ j, Y j ⊆ P j)
    (rank : ∀ j, R j = Fintype.card (I j) + N j (Y j)) :
    ∃ Q : J → Finset E, (∀ j, Rep (residual (N j) (Y j)) (markedRows L Z j) (Q j)) ∧
      ∀ j l, j ≠ l → Disjoint (Q j) (Q l) := by
  obtain ⟨_,_,early⟩ := h.guards
  exact finish_early early sub rank

end RotaPacking
