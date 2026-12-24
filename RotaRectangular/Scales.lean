module

public import RotaRectangular.Compression
public import RotaRectangular.Partition
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Data.Fintype.Option

/-! Section 6.1. The monotone root defining each cell scale is
continuous in the profiles. This uses a uniform lower bound on the
increment of the root equation, without any compactness assumption. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaRectangular

variable {P : Type*} [TopologicalSpace P] {m r : ℕ} {ρ : Finset (Occ m r) → ℕ}

namespace Scales

theorem root (ψ : P → ℝ → ℝ) (M : P → ℝ)
    (zero : ∀ p, ψ p 0 = M p) (nonneg : ∀ p, 0 ≤ M p)
    (cont : ∀ p, Continuous (ψ p)) (cont' : ∀ s, Continuous fun p => ψ p s)
    (lip : ∀ p s t, ψ p s ≤ ψ p t + 2 * |s-t|) :
    ∃ s : P → ℝ, Continuous s ∧ ∀ p, 0 ≤ s p ∧ s p ≤ M p ∧ M p ≤ 5*s p ∧
      ψ p (s p) = 3*s p := by
  let F (p : P) (t : ℝ) := 3*t - ψ p t
  have aux (p : P) : ∃ s ∈ Set.Icc 0 (M p), F p s = 0 := by
    have hF : Continuous (F p) := (continuous_const.mul continuous_id).sub (cont p)
    apply intermediate_value_Icc (nonneg p) hF.continuousOn
    constructor
    · simp [F,zero,nonneg]
    have h := lip p (M p) 0
    rw [zero,sub_zero,abs_of_nonneg (nonneg p)] at h
    unfold F; linarith
  choose s hs he using aux
  refine ⟨s,?_,fun p => ⟨(hs p).1,(hs p).2,?_,?_⟩⟩
  · refine continuous_iff_continuousAt.mpr fun p => ?_
    have hF : Continuous (fun q => |F q (s p)|) :=
      (continuous_const.sub (cont' (s p))).abs
    have hbound (q : P) : dist (s q) (s p) ≤ |F q (s p)| := by
      have hq := he q
      rw [Real.dist_eq,abs_le]
      have h1 := lip q (s q) (s p)
      have h2 := lip q (s p) (s q)
      rw [abs_sub_comm (s p)] at h2
      have hx := le_abs_self (F q (s p))
      have hy := neg_le_abs (F q (s p))
      unfold F at *
      rcases le_total (s q) (s p) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h1 h2
        constructor <;> linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1 h2
        constructor <;> linarith
    have hv := hF.tendsto p
    simp only [he,abs_zero] at hv
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hbound hv)
  · have h := lip p 0 (s p)
    rw [zero,zero_sub,abs_neg,abs_of_nonneg (hs p).1] at h
    have h' := he p
    unfold F at h'
    linarith
  · exact (sub_eq_zero.mp (he p)).symm

def gap (ρ : Finset (Occ m r) → ℕ) (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ)
    (i : Cell m) (s : ℝ) (k : Fin r) :=
  compress ρ (x i.1) c s (i.1,k) - compress ρ (y i.2) c s (i.1,k)

def score (ρ : Finset (Occ m r) → ℕ) (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ)
    (s : Cell m → ℝ) (i : Cell m) (k : Fin r) :=
  max (gap ρ x y c i (s i) k - 2 * s i) 0

theorem gap_cont (law : RowRank m r ρ)
    {x y : P → Fin m → Occ m r → ℝ} {c : P → Occ m r → ℝ} {s : P → ℝ}
    (cx : ∀ i, Continuous fun p => x p i) (cy : ∀ j, Continuous fun p => y p j)
    (cc : Continuous c) (cs : Continuous s) (i : Cell m) (k : Fin r) :
    Continuous (fun p => gap ρ (x p) (y p) (c p) i (s p) k) := by
  have ce := continuous_apply (A := fun _ : Occ m r => ℝ) (i.1,k)
  exact (ce.comp (compress_continuous law.toRankLaw law.loopless (cx i.1) cc cs)).sub
    (ce.comp (compress_continuous law.toRankLaw law.loopless (cy i.2) cc cs))

theorem gap_lip (law : RowRank m r ρ)
    (x y : Fin m → Occ m r → ℝ) (c : Occ m r → ℝ)
    (i : Cell m) (s t : ℝ) (k : Fin r) :
    gap ρ x y c i s k ≤ gap ρ x y c i t k + 2 * |s - t| := by
  unfold gap
  linarith [(abs_le.mp (compress_lipschitz law.toRankLaw law.loopless (x i.1) c s t (i.1,k))).2,
    (abs_le.mp (compress_lipschitz law.toRankLaw law.loopless (y i.2) c s t (i.1,k))).1]

theorem gap_zero (law : RowRank m r ρ)
    {x y : Fin m → Occ m r → ℝ} (c : Occ m r → ℝ)
    (hx : ∀ i, FlatProfile ρ (x i)) (hy : ∀ j, FlatProfile ρ (y j))
    (i : Cell m) (k : Fin r) :
    gap ρ x y c i 0 k = x i.1 (i.1,k) - y i.2 (i.1,k) := by
  have eq (z : Occ m r → ℝ) (hz : FlatProfile ρ z) :
      compress ρ z c 0 (i.1,k) = z (i.1,k) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp
      (compress_close law.toRankLaw law.loopless hz c le_rfl (i.1,k)))
  rw [gap,eq _ (hx _),eq _ (hy _)]


def Good (ρ : Finset (Occ m r) → ℕ) (x y : Fin m → Occ m r → ℝ)
    (c : Occ m r → ℝ) (M s : Cell m → ℝ) :=
  ∀ i, 0 ≤ s i ∧ s i ≤ M i ∧ M i ≤ 5 * s i ∧
    (0 < s i → ∃ k, gap ρ x y c i (s i) k = 3 * s i)

def IsMax (x y : Fin m → Occ m r → ℝ) (M : Cell m → ℝ) :=
  ∀ i, 0 ≤ M i ∧ (∀ k, x i.1 (i.1,k) - y i.2 (i.1,k) ≤ M i) ∧
    (0 < M i → ∃ k, x i.1 (i.1,k) - y i.2 (i.1,k) = M i)

/-- Solve one cell's equation after taking the maximum over its labels
and zero. The optional index supplies zero even for an empty family. -/
private theorem maxRoot {I : Type*} [Fintype I] (g : P → ℝ → I → ℝ) (M : P → ℝ)
    (bound : ∀ p, 0 ≤ M p ∧ (∀ k, g p 0 k ≤ M p) ∧
      (0 < M p → ∃ k, g p 0 k = M p))
    (ct : ∀ p k, Continuous fun t => g p t k)
    (cp : ∀ t k, Continuous fun p => g p t k)
    (glip : ∀ p s t k, g p s k ≤ g p t k + 2 * |s-t|) :
    ∃ u : P → ℝ, Continuous u ∧ ∀ p, 0 ≤ u p ∧ u p ≤ M p ∧ M p ≤ 5 * u p ∧
      (0 < u p → ∃ k, g p (u p) k = 3 * u p) := by
  let f (p : P) (t : ℝ) (k : Option I) := k.elim 0 (g p t)
  let ψ (p : P) (t : ℝ) := univ.sup' univ_nonempty (f p t)
  have le (p : P) (t : ℝ) (k : Option I) : f p t k ≤ ψ p t :=
    le_sup' _ (mem_univ k)
  have hz (p : P) : ψ p 0 = M p := by
    obtain ⟨hn,hm,he⟩ := bound p
    apply le_antisymm
    · refine (sup'_le_iff _ _).mpr ?_
      rintro (_|k) _
      · exact hn
      · exact hm k
    · rcases hn.eq_or_lt with h|h
      · rw [← h]; exact le p 0 none
      obtain ⟨k,hk⟩ := he h
      rw [← hk]; exact le p 0 (some k)
  have hcont (p : P) : Continuous (ψ p) := by
    apply Continuous.finset_sup'_apply (f := fun k t => f p t k)
    rintro (_|k) _
    · exact continuous_const
    exact ct p k
  have hcont' (t : ℝ) : Continuous fun p => ψ p t := by
    apply Continuous.finset_sup'_apply (f := fun k p => f p t k)
    rintro (_|k) _
    · exact continuous_const
    exact cp t k
  have lip (p : P) (s t : ℝ) : ψ p s ≤ ψ p t + 2 * |s - t| := by
    refine (sup'_le_iff _ _).mpr ?_
    rintro (_|k) _
    · exact le_add_of_le_of_nonneg (le p t none) (by positivity)
    exact (glip p s t k).trans (add_le_add_left (le p t (some k)) _)
  obtain ⟨u,cu,hu⟩ := root ψ M hz (fun p => (bound p).1) hcont hcont' lip
  refine ⟨u,cu,fun p => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hu p
  refine ⟨h1,h2,h3,fun hp => ?_⟩
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty (f p (u p))
  cases k with
  | none =>
    have hz : 3 * u p = 0 := h4.symm.trans hk
    exact (ne_of_gt (mul_pos (by norm_num : (0:ℝ) < 3) hp) hz).elim
  | some k => exact ⟨k,hk.symm.trans h4⟩

theorem scales (law : RowRank m r ρ)
    (x y : P → Fin m → Occ m r → ℝ) (c : P → Occ m r → ℝ) (M : P → Cell m → ℝ)
    (cx : ∀ i, Continuous fun p => x p i) (cy : ∀ j, Continuous fun p => y p j)
    (cc : Continuous c)
    (hx : ∀ p i, FlatProfile ρ (x p i)) (hy : ∀ p j, FlatProfile ρ (y p j))
    (hM : ∀ p, IsMax (x p) (y p) (M p)) :
    ∃ s : P → Cell m → ℝ, (∀ i, Continuous fun p => s p i) ∧
      ∀ p, Good ρ (x p) (y p) (c p) (M p) (s p) := by
  have pick (i : Cell m) : ∃ u : P → ℝ, Continuous u ∧
      ∀ p, 0 ≤ u p ∧ u p ≤ M p i ∧ M p i ≤ 5 * u p ∧
        (0 < u p → ∃ k, gap ρ (x p) (y p) (c p) i (u p) k = 3 * u p) := by
    refine maxRoot (fun p t => gap ρ (x p) (y p) (c p) i t) (fun p => M p i) ?_ ?_ ?_ ?_
    · intro p
      simp only [gap_zero law _ (hx p) (hy p)]
      exact hM p i
    · intro p k
      exact gap_cont law (x := fun _ => x p) (y := fun _ => y p) (c := fun _ => c p)
        (fun _ => continuous_const) (fun _ => continuous_const) continuous_const continuous_id i k
    · intro t k
      exact gap_cont law cx cy cc continuous_const i k
    · exact fun p s t k => gap_lip law _ _ _ i s t k
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice pick
  exact ⟨fun p i => s i p, fun i => (hs i).1, fun p i => (hs i).2 p⟩

theorem score_cont (law : RowRank m r ρ)
    {x y : P → Fin m → Occ m r → ℝ} {c : P → Occ m r → ℝ} {s : P → Cell m → ℝ}
    (cx : ∀ i, Continuous fun p => x p i) (cy : ∀ j, Continuous fun p => y p j)
    (cc : Continuous c) (cs : ∀ i, Continuous fun p => s p i)
    (i : Cell m) (k : Fin r) :
    Continuous (fun p => score ρ (x p) (y p) (c p) (s p) i k) :=
  ((gap_cont law cx cy cc (cs i) i k).sub (continuous_const.mul (cs i))).max continuous_const

theorem score_sound (law : RowRank m r ρ)
    {x y : Fin m → Occ m r → ℝ} (c : Occ m r → ℝ) {s : Cell m → ℝ}
    (hx : ∀ i, FlatProfile ρ (x i)) (hy : ∀ j, FlatProfile ρ (y j))
    (i : Cell m) (k : Fin r) (hs : 0 ≤ s i) (h : 0 < score ρ x y c s i k) :
    y i.2 (i.1,k) < x i.1 (i.1,k) := by
  have hpos := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hle := gap_lip law x y c i (s i) 0 k
  rw [gap_zero law _ hx hy,sub_zero,abs_of_nonneg hs] at hle
  linarith

end Scales
end RotaRectangular
