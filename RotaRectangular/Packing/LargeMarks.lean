module

public import RotaRectangular.Packing.FlatCount
public import RotaRectangular.Packing.Tails

/-! Section 10.1. Lower tails of the outside witness counts, summed
over the flats encoded by a minimizing row. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I Ω : Type*} [DecidableEq E] [Fintype E] [DecidableEq I] [Fintype I]
  [Fintype Ω] {ρ : Finset E → ℕ} {L : I → Finset E} {D : Finset E}
  {P : Law Ω} {X : Ω → Finset E} {q μ : ℝ} {R cut b : ℕ}

def thin (L : I → Finset E) (X : Finset E) (i : I) := L i ∩ X

omit [Fintype E] [Fintype I] [DecidableEq I] in
theorem thin_union (L : I → Finset E) (X : Finset E) (S : Finset I) :
    S.biUnion (thin L X) = S.biUnion L ∩ X := (biUnion_inter _ _ _).symm

omit [Fintype E] [Fintype I] [DecidableEq I] in
theorem thin_outside (L : I → Finset E) (X : Finset E) (S : Finset I) (F : Finset E) :
    S.biUnion (thin L X) \ F = (S.biUnion L \ F) ∩ X := by
  rw [thin_union]
  ext e
  simp only [mem_inter,mem_sdiff]
  tauto

omit [Fintype E] [DecidableEq I] in
theorem LiveFamily.outside_mean (h : LiveFamily ρ D R L)
    {S : Finset I} {F : Finset E} (w : LargeTest ρ D R cut L S F b)
    (nn : 0 ≤ q) (scale : 9 * μ ≤ 20 * ((cut : ℝ) + 1) * q) :
    9 * μ * b ≤ 20 * ((S.biUnion L \ F).card : ℝ) * q := by
  have le : (cut + 1) * b ≤ (S.biUnion L \ F).card :=
    (Nat.mul_le_mul_right b w.big).trans (h.outside w)
  have count : ((cut : ℝ) + 1) * b ≤ (S.biUnion L \ F).card := by exact_mod_cast le
  linarith [mul_le_mul_of_nonneg_right count nn,
    mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg b)]

def rich (ρ : Finset E → ℕ) (D : Finset E) (R cut : ℕ)
    (L : I → Finset E) (μ : ℝ) (Z : Finset E) : Prop :=
  ∀ b, ∀ p ∈ tests ρ D R cut L b,
    μ * b / 5 ≤ ((p.1.biUnion (thin L Z) \ p.2).card : ℝ)

def codeBound (i u b : ℕ) := i * ((i + 1) ^ b * ((u + 1) ^ b * (u + 1) ^ b))

def flatTail (i u R : ℕ) (μ : ℝ) :=
  ∑ b ∈ Icc 1 R, (codeBound i u b : ℝ) * Real.exp (-(μ * b) / 40)

omit [Fintype E] [DecidableEq I] in
theorem LiveFamily.test_tail (h : LiveFamily ρ D R L)
    {S : Finset I} {F : Finset E} (w : LargeTest ρ D R cut L S F b)
    (marks : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1)
    (scale : 9 * μ ≤ 20 * ((cut : ℝ) + 1) * q) :
    P.pr (fun ω => ((S.biUnion (thin L (X ω)) \ F).card : ℝ) < μ * b / 5) ≤
      Real.exp (-(μ * b) / 40) := by
  have sub : S.biUnion L \ F ⊆ D := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
    exact h.sub i hi
  refine le_trans (marks.lower_tail hq sub (μ * b / 5) ?_) ?_
  · intro ω bad
    rw [thin_outside] at bad
    exact bad.le
  · exact Real.exp_le_exp.mpr (by linarith [h.outside_mean w hq.1 scale])

theorem LiveFamily.rich_tail (h : LiveFamily ρ D R L)
    (marks : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1)
    (scale : 9 * μ ≤ 20 * ((cut : ℝ) + 1) * q) :
    P.pr (fun ω => ¬ rich ρ D R cut L μ (X ω)) ≤
      flatTail (Fintype.card I) D.card R μ := by
  let fail (b : ℕ) (ω : Ω) := ∃ p ∈ tests ρ D R cut L b,
    ((p.1.biUnion (thin L (X ω)) \ p.2).card : ℝ) < μ * b / 5
  have cover (ω : Ω) (hn : ¬ rich ρ D R cut L μ (X ω)) : ∃ b ∈ Icc 1 R, fail b ω := by
    unfold rich at hn
    push Not at hn
    obtain ⟨b,p,hp,lt⟩ := hn
    have size := h.between (mem_tests.mp hp)
    exact ⟨b,mem_Icc.mpr ⟨size.1,size.2.1⟩,p,hp,lt⟩
  refine (P.union_bound _ fail cover).trans (sum_le_sum (fun b _ => ?_))
  let W := tests ρ D R cut L b
  let low (p : Finset I × Finset E) (ω : Ω) :=
    ((p.1.biUnion (thin L (X ω)) \ p.2).card : ℝ) < μ * b / 5
  refine (P.union_bound W low (A := fail b) (fun _ h' => h')).trans ?_
  calc
    _ ≤ ∑ _p ∈ W, Real.exp (-(μ * b) / 40) :=
      sum_le_sum (fun _ hp => h.test_tail (mem_tests.mp hp) marks hq scale)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.count cut b)) (Real.exp_pos _).le

end RotaPacking
