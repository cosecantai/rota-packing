module
public import RotaRectangular.Profiles
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integrability of finite threshold functions and their rank discrepancies. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation MeasureTheory Set
namespace RotaRectangular
variable {E : Type*} [DecidableEq E] [Fintype E]

theorem measurable_cut (x : E → ℝ) (S : Finset E) : MeasurableSet {t | cut x t = S} := by
  have eq : {t | cut x t = S} = ⋂ e, if e ∈ S then Iic (x e) else Ioi (x e) := by
    ext t
    simp only [mem_ofPred, Finset.ext_iff, mem_cut, mem_iInter]
    apply forall_congr'
    intro i
    by_cases h : i ∈ S <;> simp [h]
  rw [eq]
  apply MeasurableSet.iInter
  intro e
  split <;> simp

theorem integrable_cut (x : E → ℝ) (f : Finset E → ℝ) (hf : f ∅ = 0) :
    IntegrableOn (fun t => f (cut x t)) (Ioi 0) := by
  let g := fun (S : Finset E) => {t | cut x t = S}.indicator (fun _ => f S)
  have hg (t : ℝ) : f (cut x t) = ∑ S, g S t := by
    symm
    rw [sum_eq_single_of_mem (cut x t) (mem_univ _)]
    · simp [g]
    · intro S _ h
      exact indicator_of_notMem (Ne.symm h : cut x t ≠ S) _
  simp_rw [hg]
  apply integrable_finsetSum
  intro S _
  by_cases hs : S.Nonempty
  · obtain ⟨e,he⟩ := hs
    unfold g
    rw [← IntegrableOn,integrableOn_indicator_iff (measurable_cut x S).nullMeasurableSet]
    refine integrableOn_const ?_
    refine ne_of_lt ((measure_mono (t := Ioc 0 (x e)) ?_).trans_lt measure_Ioc_lt_top)
    intro t ht
    exact ⟨ht.2,mem_cut.mp ((show cut x t = S from ht.1).symm ▸ he)⟩
  simp [Finset.not_nonempty_iff_eq_empty.mp hs,g,hf]

theorem integrable_inter (x y : E → ℝ) (f : Finset E → ℝ) (hf : f ∅ = 0) :
    IntegrableOn (fun t => f (cut x t ∩ cut y t)) (Ioi 0) := by
  have eq (t : ℝ) : cut x t ∩ cut y t = cut (fun e => min (x e) (y e)) t := by
    ext e; simp [le_min_iff]
  simp_rw [eq]
  exact integrable_cut _ f hf

def discrepancy (ρ : Finset E → ℕ) (x c : E → ℝ) :=
  ∫ t in Ioi (0 : ℝ), (ρ (cut x t) : ℝ) + ρ (cut c t) - 2 * ρ (cut x t ∩ cut c t)

theorem integrable_discrepancy {ρ : Finset E → ℕ} (hl : RankLaw ρ) (x c : E → ℝ) :
    IntegrableOn (fun t => (ρ (cut x t) : ℝ) + ρ (cut c t) - 2 * ρ (cut x t ∩ cut c t))
      (Ioi (0 : ℝ)) := by
  have hf : (ρ ∅ : ℝ) = 0 := by rw [Nat.eq_zero_of_le_zero (hl.bound ∅), Nat.cast_zero]
  let f := fun S => (ρ S : ℝ)
  exact ((integrable_cut x f hf).add (integrable_cut c f hf)).sub
    ((integrable_inter x c f hf).const_mul 2)


theorem integral_step {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Ioi (0 : ℝ), if t ≤ b then (1 : ℝ) else 0) = b := by
  have h : (fun t : ℝ => if t ≤ b then (1 : ℝ) else 0) = (Iic b).indicator (fun _ => 1) := by
    ext t; simp [indicator]
  rw [h,setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le hb,smul_eq_mul,mul_one,sub_zero]

theorem integrable_step (b : ℝ) :
    IntegrableOn (fun t => if t ≤ b then (1 : ℝ) else 0) (Ioi (0 : ℝ)) := by
  have h : (fun t : ℝ => if t ≤ b then (1 : ℝ) else 0) = (Iic b).indicator (fun _ => 1) := by
    ext t; simp [indicator]
  rw [h,integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet, Set.inter_comm,
    Ioi_inter_Iic]
  exact integrableOn_const measure_Ioc_lt_top.ne

end RotaRectangular
