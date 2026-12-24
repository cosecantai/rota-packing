module

public import RotaRectangular.Greedy
public import RotaRectangular.Steps

/-! Threshold integrals and the rank functional in Sections 3–4. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation MeasureTheory
namespace RotaRectangular

variable {E : Type*} [DecidableEq E] [Fintype E] {ρ : Finset E → ℕ}
variable (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)

def value (ρ : Finset E → ℕ) (x : E → ℝ) :=
  ∫ t in Set.Ioi (0 : ℝ), (ρ (cut x t) : ℝ)

def overlap (x y : E → ℝ) := ∑ e, min (x e) (y e)

theorem countIntegral {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (I : Finset E) :
    (∫ t in Set.Ioi (0 : ℝ), ((I ∩ cut x t).card : ℝ)) = ∑ e ∈ I, x e := by
  have step (t : ℝ) : ((I ∩ cut x t).card : ℝ) = ∑ e ∈ I, if t ≤ x e then 1 else 0 := by
    rw [sum_boole]
    congr 2
    ext; simp
  simp_rw [step]
  rw [integral_finsetSum _ (fun i _ => integrable_step (x i))]
  exact sum_congr rfl fun i _ => integral_step (hx i)

theorem overlap_integral {x y : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, 0 ≤ y e) :
    (∫ t in Set.Ioi (0 : ℝ), ((cut x t ∩ cut y t).card : ℝ)) = overlap x y := by
  have eq (t : ℝ) : cut x t ∩ cut y t = univ ∩ cut (fun e => min (x e) (y e)) t := by
    ext; simp [le_min_iff]
  simp_rw [eq]
  exact countIntegral (fun e => le_min (hx e) (hy e)) _

include hl

theorem value_attained {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    ∃ I, ρ I = I.card ∧ value ρ x = ∑ e ∈ I, x e := by
  obtain ⟨I,_,hi,all⟩ := greedyCuts hl x univ
  simp only [univ_inter] at all
  refine ⟨I,hi,?_⟩
  unfold value
  simp_rw [all]
  exact countIntegral hx I

theorem value_integrable (x : E → ℝ) :
    IntegrableOn (fun t => (ρ (cut x t) : ℝ)) (Set.Ioi (0 : ℝ)) :=
  integrable_cut x (fun S => (ρ S : ℝ)) (by simp [Nat.eq_zero_of_le_zero (hl.bound ∅)])

theorem dist_eq (x y : E → ℝ) : discrepancy ρ x y =
    value ρ x + value ρ y - 2 *
      ∫ t in Set.Ioi (0 : ℝ), (ρ (cut x t ∩ cut y t) : ℝ) := by
  have hi := integrable_inter x y (fun S => (ρ S : ℝ))
    (by simp [Nat.eq_zero_of_le_zero (hl.bound ∅)])
  unfold discrepancy value
  rw [← integral_add (value_integrable hl x) (value_integrable hl y), ← integral_const_mul]
  exact integral_sub ((value_integrable hl x).add (value_integrable hl y)) (hi.const_mul 2)

theorem value_cap {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (ind : ∀ t, 0 < t → ρ (cut u t) = (cut u t).card) {y z : E → ℝ}
    (hy : ∀ e, 0 ≤ y e) (hz : ∀ e, 0 ≤ z e) :
    overlap y u + overlap z u ≤ (∑ e, u e) +
      ∫ t in Set.Ioi (0 : ℝ), (ρ (cut y t ∩ cut z t) : ℝ) := by
  have eq : (∫ t in Set.Ioi (0 : ℝ), ((cut u t).card : ℝ)) = ∑ e, u e := by
    simpa using countIntegral hu univ
  have hi (x : E → ℝ) := integrable_inter x u (fun S => (S.card : ℝ)) (by simp)
  have hj := integrable_inter y z (fun S => (ρ S : ℝ))
    (by simp [Nat.eq_zero_of_le_zero (hl.bound ∅)])
  have hk := integrable_cut u (fun S => (S.card : ℝ)) (by simp)
  rw [← overlap_integral hy hu, ← overlap_integral hz hu, ← eq,
    ← integral_add (hi y) (hi z), ← integral_add hk hj]
  apply setIntegral_mono_on ((hi y).add (hi z)) (hk.add hj) measurableSet_Ioi
  intro t ht
  let Y := cut y t ∩ cut u t
  let Z := cut z t ∩ cut u t
  have h₁ : (Y ∪ Z).card ≤ (cut u t).card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have h₂ : (Y ∩ Z).card ≤ ρ (cut y t ∩ cut z t) := by
    rw [← indepSubset hl (ind t ht) (show Y ∩ Z ⊆ cut u t from
      inter_subset_left.trans inter_subset_right)]
    exact hl.mono (inter_subset_inter inter_subset_left inter_subset_left)
  have h := (card_union_add_card_inter Y Z).symm.trans_le (Nat.add_le_add h₁ h₂)
  simp only [Pi.add_apply]
  exact_mod_cast h

omit hl in
theorem value_of_indep {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (ind : ∀ t, 0 < t → ρ (cut u t) = (cut u t).card) :
    value ρ u = ∑ e, u e := by
  rw [← countIntegral hu univ]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp [ind t ht]

include h0
theorem value_close (x : E → ℝ) : value ρ (closeProfile ρ x) = value ρ x := by
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  simp only [close_cut hl h0 _ ht,cl_rank hl]

theorem centerIntegrated {m : ℕ} (hm : 0 < m) {u y : E → ℝ}
    (hu : ∀ e, 0 ≤ u e) (hy : ∀ e, 0 ≤ y e) :
    m * value ρ (center ρ m u) - 2 * overlap (center ρ m u) u ≤
    m * value ρ y - 2 * overlap y u := by
  have calcCost (z : E → ℝ) (hz : ∀ e, 0 ≤ z e) :
      m * value ρ z - 2 * overlap z u =
      ∫ t in Set.Ioi (0 : ℝ), (m : ℝ) * ρ (cut z t) - 2 * ((cut z t ∩ cut u t).card : ℝ) := by
    rw [integral_sub ((value_integrable hl z).const_mul (m : ℝ))
      ((integrable_inter z u (fun S => (S.card : ℝ)) (by simp)).const_mul 2),
      integral_const_mul, integral_const_mul, overlap_integral hz hu]
    rfl
  have intg (z : E → ℝ) := ((value_integrable hl z).const_mul (m : ℝ)).sub
    ((integrable_inter z u (fun S => (S.card : ℝ)) (by simp)).const_mul 2)
  rw [calcCost _ (center_flat hl h0 hm u).1,calcCost _ hy]
  exact setIntegral_mono_on (intg _) (intg _) measurableSet_Ioi
    (fun t ht => centerOptimal hl h0 hm u ht (cut y t))

/-- Integrate one extra rank unit on the interval on which a witness
is spanned by the column but not by the row. -/
theorem reverseGap {u : E → ℝ} (hu : ∀ e, 0 ≤ u e)
    (ind : ∀ t, 0 < t → ρ (cut u t) = (cut u t).card)
    {y : E → ℝ} (hy : ∀ e, 0 ≤ y e) (e : E) :
    y e + overlap y u ≤ closeProfile ρ u e + value ρ y := by
  have hi := integrable_inter y u (fun S => (S.card : ℝ)) (by simp)
  have hx := (close_flat hl h0 u).1 e
  rw [← overlap_integral hy hu, ← integral_step (hy e), ← integral_step hx]
  unfold value
  rw [← integral_add (integrable_step _) hi,
    ← integral_add (integrable_step _) (value_integrable hl y)]
  apply setIntegral_mono_on ((integrable_step _).add hi)
    ((integrable_step _).add (value_integrable hl y)) measurableSet_Ioi
  intro t ht
  simp only [Pi.add_apply]
  let D := cut y t ∩ cut u t
  have eq : ρ D = D.card := indepSubset hl (ind t ht) inter_subset_right
  have weak : (D.card : ℝ) ≤ ρ (cut y t) := Nat.cast_le.mpr
    (eq.symm.trans_le (hl.mono inter_subset_left))
  by_cases h : t ≤ y e
  · rw [ite_eq_left h]
    by_cases k : t ≤ closeProfile ρ u e
    · rw [ite_eq_left k]; exact add_le_add le_rfl weak
    rw [ite_eq_right k, zero_add, add_comm]
    have out : e ∉ cl ρ D := by
      intro hm
      apply k
      rw [← mem_cut,close_cut hl h0 _ ht]
      exact cl_mono hl inter_subset_right hm
    have lt : ρ D < ρ (insert e D) :=
      lt_of_le_of_ne (hl.mono (subset_insert _ _)) (fun eq => out (mem_cl.mpr eq.symm))
    have hle := hl.mono (insert_subset (mem_cut.mpr h) (show D ⊆ cut y t from inter_subset_left))
    exact_mod_cast (show D.card + 1 ≤ ρ (cut y t) from by omega)
  · rw [ite_eq_right h]
    exact add_le_add (by split <;> norm_num) weak

end RotaRectangular
