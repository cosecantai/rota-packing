module

public import RotaRectangular.Packing.EarlyChance

/-! The concrete family of guards in one column. These consist of the
individual lists and witnesses indexed by the flat codes of Section 10.1. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I J C : Type*} [DecidableEq E] [Fintype E] [Fintype I] [DecidableEq I]
  {ρ : Finset E → ℕ} {L : I → Finset E} {Z D : Finset E}
  {μ t : ℝ} {R k d cut : ℕ} {g : C → Guard J E} {j : J}

abbrev Monitor (ρ : Finset E → ℕ) (D : Finset E) (R cut : ℕ) (L : I → Finset E) :=
  I ⊕ (Σ b : ↥(Icc 1 R), ↥(tests ρ D R cut L b.val))

def watched (A : I → Finset E) (p : Finset I × Finset E) := p.1.biUnion A \ p.2

def monitor (ρ : Finset E → ℕ) (D : Finset E) (R cut : ℕ) (L : I → Finset E)
    (Z : Finset E) (k : ℕ) (j : J) : Monitor ρ D R cut L → Guard J E :=
  Sum.elim (fun i => ⟨j,thin L Z i,k⟩)
    (fun u => let W := watched (thin L Z) u.2.val
              ⟨j,W,(W.card : ℝ) / 2⟩)

def guardCost (i u R k : ℕ) (μ t : ℝ) :=
  i * Real.exp (-(t * k) / 2) + flatTail i u R (2 * t * μ)

omit [DecidableEq I] in
theorem monitor_owner (a : Monitor ρ D R cut L) :
    (monitor ρ D R cut L Z k j a).owner = j := by
  cases a <;> rfl

omit [DecidableEq I] in
theorem monitor_sub (a : Monitor ρ D R cut L) :
    (monitor ρ D R cut L Z k j a).watch ⊆ univ.biUnion (thin L Z) := by
  rcases a with i | ⟨b,p⟩
  · exact fun _ he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

omit [DecidableEq I] in
theorem monitor_lists (embed : ∀ a, ∃ c, g c = monitor ρ D R cut L Z k j a) :
    Lists (thin L Z) g j k := by
  intro i
  obtain ⟨c,hc⟩ := embed (.inl i)
  exact ⟨c,by rw [hc]; exact ⟨rfl,rfl,le_rfl⟩⟩

omit [DecidableEq I] in
theorem Marked.witnesses (h : Marked ρ D L Z R k cut μ) (orig : LiveFamily ρ D R L)
    (enough : 10 * (k : ℝ) ≤ μ)
    (embed : ∀ a, ∃ c, g c = monitor ρ D R cut L Z k j a) :
    LargeTests ρ D R (thin L Z) g j k cut := by
  intro S big F flat deficient
  obtain ⟨b,pos,le,test⟩ := orig.test big flat deficient
  have mem : (S,F) ∈ tests ρ D R cut L b := mem_tests.mpr test
  let a : Monitor ρ D R cut L := .inr ⟨⟨b,mem_Icc.mpr ⟨pos,le⟩⟩,⟨(S,F),mem⟩⟩
  obtain ⟨c,hc⟩ := embed a
  refine ⟨c,?_,?_,?_⟩
  · rw [hc]; rfl
  · rw [hc]; exact Subset.rfl
  rw [hc]
  let W := S.biUnion (thin L Z) \ F
  change (W.card : ℝ) / 2 + ((k * (R - ρ F) : ℕ) : ℝ) ≤ W.card
  have bound : ((k * (R - ρ F) : ℕ) : ℝ) ≤ (k : ℝ) * b := by
    exact_mod_cast Nat.mul_le_mul_left k (orig.between test).2.2
  have richW : μ * b / 5 ≤ (W.card : ℝ) := h.groups b (S,F) mem
  linarith [mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (α := ℝ) b)]

omit [DecidableEq I] in
theorem Marked.charge (h : Marked ρ D L Z R k cut μ)
    (payLists : 8 * (d : ℝ) * μ ≤ k * (k : ℝ)) (paySets : 8 * d ≤ k)
    (j : J) (a : Monitor ρ D R cut L) :
    4 * (d : ℝ) * (monitor ρ D R cut L Z k j a).watch.card ≤
      k * (monitor ρ D R cut L Z k j a).limit := by
  rcases a with i|⟨b,p⟩
  · change 4 * (d : ℝ) * (thin L Z i).card ≤ (k : ℝ) * k
    linarith [mul_le_mul_of_nonneg_left (h.lists i) (Nat.cast_nonneg (α := ℝ) d)]
  · let W := watched (thin L Z) p.val
    change 4 * (d : ℝ) * W.card ≤ (k : ℝ) * ((W.card : ℝ) / 2)
    have le : 8 * (d : ℝ) ≤ k := by exact_mod_cast paySets
    linarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) W.card)]

theorem Marked.cost (h : Marked ρ D L Z R k cut μ) (orig : LiveFamily ρ D R L)
    (pos : 0 < t) (j : J) :
    ∑ a, Real.exp (-(t * (monitor ρ D R cut L Z k j a).limit) / 2) ≤
      guardCost (Fintype.card I) D.card R k μ t := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  unfold guardCost
  apply add_le_add
  · change (∑ _i : I, Real.exp (-(t * k) / 2)) ≤ _
    rw [sum_const,nsmul_eq_mul,card_univ]
  · unfold flatTail
    rw [← sum_finset_coe _ (Icc 1 R)]
    apply sum_le_sum
    intro b _
    let V := tests ρ D R cut L b.val
    let r := Real.exp (-(2 * t * μ * b.val) / 40)
    have each (p : ↥V) : Real.exp (-(t * (monitor ρ D R cut L Z k j
        (.inr ⟨b,p⟩)).limit) / 2) ≤ r := by
      have many : μ * b.val / 5 ≤ ((watched (thin L Z) p.val).card : ℝ) :=
        h.groups _ _ p.property
      change Real.exp (-(t * (((watched (thin L Z) p.val).card : ℝ) / 2)) / 2) ≤
        Real.exp (-(2 * t * μ * b.val) / 40)
      rw [Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left many pos.le]
    refine (sum_le_sum (fun p _ => each p)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (orig.count cut _)) (Real.exp_pos _).le

end RotaPacking
