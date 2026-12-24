module

public import RotaRectangular.Packing.Columns

/-! The deterministic end of the packing proof. The input is a main
outcome, unspecialized late proposals, and marked lists with rank and
count estimates. No matching of proposals or marked lists is given. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular

namespace RotaPacking

variable {n m : ℕ}

/-- Finite data at the end of proposal sampling. The guard index is
finite and arbitrary so the family may include all specified witnesses. -/
structure Plan (n m : ℕ) where
  early : Fin m → Finset (Fin n)
  late : Fin m → Finset (Fin n)
  played : Fin m → Finset (Token n)
  props : Fin m → Finset (Token n)
  marked : (j : Fin m) → ↥(early j) → Finset (Token n)
  live : Fin m → Finset (Token n)
  cutoff : Fin m → ℕ
  k : ℕ
  d : ℕ
  t : ℝ
  guards : ℕ
  g : Fin guards → Guard (Fin m) (Token n)

namespace Plan

variable {ρ : Fin m → Finset (Token n) → ℕ} {p : Plan n m}

def holesCount (p : Plan n m) (j : Fin m) := (p.early j).card + (p.late j).card

def pendingRank (p : Plan n m) (ρ : Fin m → Finset (Token n) → ℕ) (j : Fin m) :=
  residual (ρ j) (p.played j)

/-- The required deterministic conditions. Pairs of different columns
may share proposals and marked tokens. The two stages below resolve
these overlaps by separate mechanisms. -/
structure Good (p : Plan n m) (ρ : Fin m → Finset (Token n) → ℕ) : Prop where
  rows : ∀ j l, Disjoint (p.early j) (p.late l)
  playedRows : ∀ j, Covers (p.played j) (p.late j ∪ p.early j)ᶜ
  playedRank : ∀ j, ρ j (p.played j) = (p.played j).card
  freshMain : ∀ j l, j ≠ l → Disjoint (p.played j) (p.played l)
  freshLate : ∀ j l, Disjoint (p.played j) (p.props l)
  freshEarly : ∀ j l, Disjoint (p.played j) (allTokens p.marked l)
  proposedRank : ∀ j, p.pendingRank ρ j (p.props j) = (p.props j).card
  hall : LateHall p.late p.props
  markedRow : ∀ j i, ∀ e ∈ p.marked j i, e.1 = i.val
  bounds : Early (p.pendingRank ρ) p.marked p.live p.props p.holesCount p.cutoff p.g p.k p.d p.t

theorem row_disjoint {U V : Finset (Token n)} {S T : Finset (Fin n)}
    (u : Covers U S) (v : Covers V T) (d : Disjoint S T) : Disjoint U V :=
  disjoint_left.mpr fun e he hf => disjoint_left.mp d (u.rows e he) (v.rows e hf)

theorem finish (h : p.Good ρ) (law : ∀ j, RankLaw (ρ j)) : ∃ Q, Packed ρ Q := by
  obtain ⟨Y,sub,late,dl⟩ := late_matching h.hall
  have yl (j : Fin m) : p.pendingRank ρ j (Y j) = (Y j).card :=
    indep_subset (h.bounds.laws j) (h.proposedRank j) (sub j)
  have rk (j : Fin m) : p.holesCount j =
      Fintype.card ↥(p.early j) + p.pendingRank ρ j (Y j) := by
    rw [yl,(late j).card,Fintype.card_coe]
    rfl
  obtain ⟨Z,early,de⟩ := finish_early h.bounds sub rk
  have ez (j : Fin m) : Covers (Z j) (p.early j) :=
    covers_of_rep (h.markedRow j) (early j)
  have rows (j : Fin m) : Covers (p.played j ∪ (Y j ∪ Z j)) univ := by
    have h1 := (late j).union (ez j) (h.rows j j).symm
    have h2 := (h.playedRows j).union h1 disjoint_compl_left
    rw [show (p.late j ∪ p.early j)ᶜ ∪ (p.late j ∪ p.early j) = univ by
      ext i
      simp only [mem_union,mem_compl,mem_univ]
      tauto] at h2
    exact h2
  have joint (j : Fin m) : p.pendingRank ρ j (Y j ∪ Z j) = (Y j ∪ Z j).card :=
    (lift_indep (h.bounds.laws j) (yl j) (early j).indep).1
  have py (j l : Fin m) : Disjoint (p.played j) (Y l) := (h.freshLate j l).mono_right (sub l)
  have pz (j l : Fin m) : Disjoint (p.played j) (Z l) :=
    (h.freshEarly j l).mono_right (early l).sub
  have zy (j l : Fin m) : Disjoint (Z j) (Y l) := row_disjoint (ez j) (late l) (h.rows j l)
  refine ⟨fun j => p.played j ∪ (Y j ∪ Z j),fun j l ne => ?_,
    fun j => (rows j).complete,fun j => ?_⟩
  · simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨h.freshMain j l ne,(py l j).symm,(pz l j).symm⟩,
      ⟨py j l,dl j l ne,zy j l⟩,⟨pz j l,(zy l j).symm,de j l ne⟩⟩
  · rw [(lift_indep (law j) (h.playedRank j) (joint j)).1,(rows j).card,card_univ,Fintype.card_fin]

end Plan

/-- The sampling and concentration argument has to produce a good
plan. This theorem discharges the deterministic matching and assembly
once those estimates are supplied. -/
theorem rankPacking_of_plans
    (construct : ∀ ρ : Fin m → Finset (Token n) → ℕ, (∀ j, RowRank n n (ρ j)) →
      ∃ p : Plan n m, p.Good ρ) : RankPacking n m := by
  intro ρ rows
  obtain ⟨p,h⟩ := construct ρ rows
  exact Plan.finish h (fun j => (rows j).toRankLaw)

/-- The draft uses a = A B and m = n - ceil (4 a sqrt(n log n)). -/
def width (a : ℝ) (n : ℕ) := n - ⌈4 * a * errorScale n⌉₊

theorem width_lower {a : ℝ} (ha : 1 ≤ a) (hn : ⌈Real.exp 1⌉₊ ≤ n) :
    (n : ℝ) - 5 * a * errorScale n ≤ width a n := by
  have ne : Real.exp 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have pos := (Real.exp_pos 1).trans_le ne
  have hlog := (Real.le_log_iff_exp_le pos).mpr ne
  have one : (1 : ℝ) ≤ n := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hs : 1 ≤ errorScale n := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le one hlog)
  have ash := one_le_mul_of_one_le_of_one_le ha hs
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 4 * a * errorScale n by positivity)
  have sub : (n : ℝ) ≤ width a n + (⌈4 * a * errorScale n⌉₊ : ℝ) := by
    exact_mod_cast (show n ≤ width a n + ⌈4 * a * errorScale n⌉₊ by unfold width; omega)
  linarith

/-- The remaining hypothesis is the existence of successful finite plans
for the prescribed width, uniformly for large n. The conclusion quantifies
over actual matroids including rows with overlapping labels. -/
theorem packing_of_plans {a : ℝ} {N : ℕ} (ha : 1 ≤ a)
    (produce : ∀ n ≥ N, ∀ ρ : Fin (width a n) → Finset (Token n) → ℕ,
      (∀ j, RowRank n n (ρ j)) → ∃ p : Plan n (width a n), p.Good ρ) :
    PackingTarget := by
  apply packing_target_of_rank
  refine ⟨5 * a,by linarith,max N ⌈Real.exp 1⌉₊,fun n hn => ?_⟩
  obtain ⟨large,log⟩ := max_le_iff.mp hn
  exact ⟨width a n,width_lower ha log,rankPacking_of_plans (produce n large)⟩

end RotaPacking
