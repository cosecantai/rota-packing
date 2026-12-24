module

public import RotaRectangular.Packing.Representatives
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Expected losses in a single choice of independent representatives.
The estimates need only the individual inclusion bounds and an absolute
cap on the size of the intersection with a monitored set. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I : Type*} [DecidableEq E] [Fintype E] [Fintype I]
  {ρ : Finset E → ℕ} {B : I → Finset E} {U F : Finset E}
  {w : Finset E → ℝ} {k : ℕ}

def available (B : I → Finset E) (F : Finset E) (i : I) := B i \ F

omit [Fintype I] [Fintype E] in
theorem Separated.available (sep : Separated B) (F : Finset E) :
    Separated (available B F) :=
  fun i j hn => (sep i j hn).mono sdiff_subset sdiff_subset

omit [Fintype E] in
theorem available_sub (B : I → Finset E) (F : Finset E) :
    univ.biUnion (available B F) ⊆ univ.biUnion B := by
  intro e he
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp h).1⟩

omit [Fintype E] in
theorem Rep.restore (h : Rep ρ (available B F) U) : Rep ρ B U ∧ Disjoint U F := by
  have d : Disjoint U F := by
    apply disjoint_left.mpr
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (h.sub he)
    exact (mem_sdiff.mp hi).2
  refine ⟨⟨h.sub.trans (available_sub _ _),fun i => ?_,h.indep⟩,d⟩
  have eq : B i ∩ U = available B F i ∩ U := by
    ext e
    simp only [available,mem_inter,mem_sdiff]
    exact ⟨fun he => ⟨⟨he.1,disjoint_left.mp d he.2⟩,he.2⟩,fun he => ⟨he.1.1,he.2⟩⟩
  rw [eq,h.one]

omit [Fintype E] in
theorem Rep.card (sep : Separated B) (h : Rep ρ B U) : U.card = Fintype.card I := by
  rw [← sep.sum_inter h.sub]
  simp [inter_comm U,h.one]

def hits (W U : Finset E) : ℝ := (W ∩ U).card

omit [Fintype E] in
theorem hits_mono (W : Finset E) (h : U ⊆ F) : hits W U ≤ hits W F :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl h))

omit [Fintype E] in
theorem hits_union (W U F : Finset E) : hits W (U ∪ F) ≤ hits W U + hits W F := by
  unfold hits
  rw [inter_union_distrib_left]
  exact_mod_cast card_union_le (W ∩ U) (W ∩ F)

theorem expected_hits (hw : RepLaw ρ B w)
    (cap : ∀ e, (∑ U, w U * indicator U e) ≤ 1 / (k : ℝ))
    (W : Finset E) {D : Finset E} (sub : univ.biUnion B ⊆ D) :
    ∑ U, w U * hits W U ≤ hits W D / k := by
  have eq (U : Finset E) : w U * hits W U =
      ∑ e ∈ W ∩ D, w U * indicator U e := by
    by_cases hz : w U = 0
    · simp [hz]
    · have us := (hw.support U hz).sub.trans sub
      rw [← mul_sum]
      change w U * hits W U = w U * mass (indicator U) (W ∩ D)
      rw [mass_indicator,inter_assoc,inter_eq_right.mpr us]
      rfl
  simp_rw [eq]
  rw [sum_comm]
  refine (sum_le_sum (fun e (_ : e ∈ W ∩ D) => cap e)).trans_eq ?_
  simp [hits,div_eq_mul_inv]

theorem exp_mean {Ω : Type*} [Fintype Ω] (p z : Ω → ℝ)
    (nn : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    (bounds : ∀ a, p a ≠ 0 → 0 ≤ z a ∧ z a ≤ 1) :
    ∑ a, p a * Real.exp (z a) ≤ Real.exp (2 * ∑ a, p a * z a) := by
  calc
    _ ≤ ∑ a, (p a + 2 * (p a * z a)) := by
      apply sum_le_sum
      intro a _
      by_cases hz : p a = 0
      · simp [hz]
      obtain ⟨lo,hi⟩ := bounds a hz
      have b := Real.abs_exp_sub_one_le (show |z a| ≤ 1 by rw [abs_of_nonneg lo]; exact hi)
      rw [abs_of_nonneg lo] at b
      have le := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b) (nn a)
      linarith
    _ = 2 * (∑ a, p a * z a) + 1 := by
      rw [sum_add_distrib,← mul_sum,total,add_comm]
    _ ≤ _ := Real.add_one_le_exp _

theorem exp_hits (hw : RepLaw ρ B w)
    (cap : ∀ e, (∑ U, w U * indicator U e) ≤ 1 / (k : ℝ))
    (W : Finset E) {D : Finset E} (sub : univ.biUnion B ⊆ D)
    {t : ℝ} (pos : 0 < t) (small : t * hits W D ≤ 1) :
    ∑ U, w U * Real.exp (t * hits W U) ≤ Real.exp (2 * (t * (hits W D / k))) := by
  have bound (U : Finset E) (hu : w U ≠ 0) : 0 ≤ t * hits W U ∧ t * hits W U ≤ 1 :=
    ⟨mul_nonneg pos.le (Nat.cast_nonneg _), (mul_le_mul_of_nonneg_left
      (hits_mono _ ((hw.support U hu).sub.trans sub)) pos.le).trans small⟩
  refine (exp_mean w (fun U => t * hits W U) hw.nn hw.total bound).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (expected_hits hw cap W sub) pos.le)
  rw [mul_sum]
  exact sum_le_sum fun U _ => le_of_eq (by ring)

theorem choose_small {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (nn : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1) (g : Ω → ℝ)
    (lt : (∑ a, p a * g a) < 1) : ∃ a, p a ≠ 0 ∧ g a < 1 := by
  by_contra! all
  refine lt.not_ge (total.symm.trans_le (sum_le_sum (fun a _ => ?_)))
  by_cases hz : p a = 0
  · simp [hz]
  · exact le_mul_of_one_le_right (nn _) (all a hz)

end RotaPacking
