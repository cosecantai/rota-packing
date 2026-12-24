module

public import RotaRectangular.Packing.RowDensity

/-! Conditional Hall bound for one complete row of independent samples.
The regularity and the initial sparse-set hypotheses refer to the lists
before sampling this row. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Bipartite

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {G H : X → Finset Y} {U : Finset Y} {h s t : ℕ} {d q z : ℝ}

def Hall (G : X → Finset Y) := ∀ S : Finset X, S.card ≤ (S.biUnion G).card

def Sparse (G : X → Finset Y) (t : ℕ) :=
  ∀ S : Finset X, 9 ≤ S.card → S.card ≤ t → ∀ Z : Finset Y, Z.card + 1 = S.card →
    ∃ x ∈ S, (G x ∩ Z).card < 8

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem Sparse.restrict (h : Sparse G t) (sub : ∀ x, H x ⊆ G x) : Sparse H t := by
  intro S hs le Z eq
  obtain ⟨x,hx,small⟩ := h _ hs le _ eq
  exact ⟨x,hx,(card_le_card (inter_subset_inter_right (sub _))).trans_lt small⟩

omit [Fintype X] [Fintype Y] in
theorem Sparse.exclude (sparse : Sparse G t) (sub : ∀ x, H x ⊆ G x)
    (large : ∀ x, 8 ≤ (H x).card) {S : Finset X} (fail : Minimal H S) :
    t < S.card := by
  obtain ⟨x,hx⟩ := fail.nonempty
  have nine : 9 ≤ S.card := by
    rw [← fail.deficit]
    exact Nat.add_le_add_right ((large x).trans (card_le_card
      (show H x ⊆ S.biUnion H from fun _ hy => mem_biUnion.mpr ⟨x,hx,hy⟩))) 1
  by_contra! le
  obtain ⟨i,hi,bad⟩ := sparse _ nine le _ fail.deficit
  have inc : H i ⊆ G i ∩ S.biUnion H :=
    fun _ hy => mem_inter.mpr ⟨sub _ hy,mem_biUnion.mpr ⟨i,hi,hy⟩⟩
  exact bad.not_ge ((large i).trans (card_le_card inc))

namespace Regular

variable (r : Regular G U q d)
include r

omit [Fintype Y] [DecidableEq X] in
theorem rooms (th : (h : ℝ) ≤ d/20) :
    roomFor G h (d/3) ∧ roomFor G h (9/10 * d) := by
  constructor <;> intro x <;> linarith [r.minL x,r.positive]

theorem size_tail (sparse : Sparse G t) (gap : t + Fintype.card X ≤ U.card)
    (th : (h : ℝ) ≤ d/20) (many : 1000 ≤ h)
    (high : 100 * (1 + Real.log (U.card / ((U.card:ℝ) - Fintype.card X))) ≤ h)
    (sp : 0 < s) (su : s ≤ Fintype.card X) :
    (rowLaw (show 0 < d/3 from div_pos r.positive (by norm_num)) G h).pr (badSize s) ≤
      (Fintype.card (X ⊕ Y) * d + 1) * Real.exp (-(10 * (t:ℝ))) := by
  let hw : 0 < d/3 := div_pos r.positive (by norm_num)
  have dp := r.positive
  obtain ⟨room,floor⟩ := r.rooms th
  by_cases short : s ≤ t
  · have no : (rowLaw hw G h).pr (badSize s) = 0 := by
      rw [Law.pr]
      refine Eq.trans ?_ ((rowLaw hw G h).mean_const 0)
      apply Law.mean_congr
      intro a ha
      apply bit_no
      rintro ⟨S,hs,fail⟩
      have large (x : X) : 8 ≤ (picked a x).card := by rw [picked_card room ha]; omega
      have := sparse.exclude (picked_sub ha) large fail
      omega
    rw [no]
    positivity
  by_cases small : 3*s ≤ 2*U.card
  · obtain ⟨Δ,dpos,deg,bd⟩ := r.bound
    refine (small_hall hw room dp floor (r.small small) sp many dpos deg bd).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (Real.exp_le_exp.mpr (by gcongr; omega)) (Real.exp_pos _).le (by positivity)
  · let k := U.card + 1 - s
    have ks : k+s = U.card+1 := by unfold k; have := r.fewer; omega
    have kt : t ≤ k := by omega
    have ratio : 0 < (U.card:ℝ) - Fintype.card X := sub_pos.mpr (Nat.cast_lt.mpr r.fewer)
    have one : 1 ≤ U.card / ((U.card:ℝ) - Fintype.card X) :=
      (one_le_div ratio).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card X)])
    have vq : (U.card : ℝ) ≤ k * (U.card / ((U.card:ℝ) - Fintype.card X)) := by
      have bound : (U.card : ℝ) - Fintype.card X ≤ k := by
        rw [sub_le_iff_le_add]
        exact_mod_cast (show U.card ≤ k + Fintype.card X by omega)
      rw [← mul_div_assoc,le_div_iff₀ ratio,mul_comm (k:ℝ)]
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    refine (large_hall hw room r.allowed (by positivity) r.maxL (r.large (by omega) ks)
      su r.fewer ks one vq many high).trans ?_
    calc
      _ ≤ Real.exp (-(10 * (t:ℝ))) := Real.exp_le_exp.mpr (by gcongr)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left (by positivity))

theorem hall_tail (sparse : Sparse G t) (gap : t + Fintype.card X ≤ U.card)
    (th : (h : ℝ) ≤ d/20) (many : 1000 ≤ h)
    (high : 100 * (1 + Real.log (U.card / ((U.card:ℝ) - Fintype.card X))) ≤ h) :
    (rowLaw (show 0 < d/3 from div_pos r.positive (by norm_num)) G h).pr
        (fun a => ¬ Hall (picked a)) ≤
      Fintype.card X * ((Fintype.card (X ⊕ Y) * d + 1) * Real.exp (-(10 * (t:ℝ)))) := by
  let B := Icc 1 (Fintype.card X)
  let hw : 0 < d/3 := div_pos r.positive (by norm_num)
  have cover (a : Draws h X Y) (ha : ¬ Hall (picked a)) : ∃ s ∈ B, badSize s a := by
    unfold Hall at ha
    push Not at ha
    obtain ⟨S,hs⟩ := ha
    obtain ⟨V,hm⟩ := minimal_of_failure hs
    exact ⟨V.card,mem_Icc.mpr ⟨card_pos.mpr hm.nonempty,card_le_univ _⟩,V,rfl,hm⟩
  refine ((rowLaw hw G h).union_bound B badSize cover).trans ?_
  refine (sum_le_sum (s:=B) (fun i hi => r.size_tail sparse gap th many high
    (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)).trans_eq ?_
  simp [B,Nat.card_Icc]

end Regular
end RotaPacking.Bipartite
