module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Data.Fintype.Prod

/-! Section 6. Disjoint pairs of algebraically independent multipliers require
at least one parameter per ratio. We count both members of each pair in the
algebraic matroid, adjoining the denominators to the parameters. -/

@[expose] public section

namespace RotaRectangular
open AlgebraicIndependent Cardinal

theorem independentReals (ι : Type*) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have inf : Infinite s := by
    by_contra! fin
    let K := Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))
    have alg : Algebra.IsAlgebraic K ℝ := hs.isAlgebraic
    have small : #K ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr hs.1.aevalEquiv.toEquiv]
      exact MvPolynomial.cardinalMk_le_max.trans
        (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
    exact aleph0_lt_mk (α := ℝ) |>.not_ge
      ((Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le small le_rfl))
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : ι → s := fun i => Infinite.natEmbedding s (e i).val
  exact ⟨_, hs.1.comp f (fun _ _ h => e.injective
    (Fin.ext ((Infinite.natEmbedding s).injective h)))⟩

private theorem rationalInClosure {S : Set ℝ} {z : ℝ}
    (hz : z ∈ IntermediateField.adjoin ℚ S) :
    z ∈ (matroid ℚ ℝ).closure S := by
  rw [matroid_closure_eq]
  let K := Algebra.adjoin ℚ S
  let L := Subalgebra.algebraicClosure K ℝ
  change z ∈ L
  refine IntermediateField.adjoin_induction ℚ (motive := fun x _ => x ∈ L)
    (fun x hx => ?_) (fun a => ?_) (fun _ _ _ _ => add_mem) (fun _ _ => ?_)
    (fun _ _ _ _ => mul_mem) hz
  · exact L.algebraMap_mem (⟨x,Algebra.subset_adjoin hx⟩ : K)
  · exact L.algebraMap_mem (algebraMap ℚ K a)
  · exact fun h => IsAlgebraic.inv (R := K) h

private theorem rng {T : Type*} [Fintype T] (f : T → ℝ) :
    (Set.range f).encard ≤ (Fintype.card T : ℕ∞) := by
  rw [← Set.image_univ]
  simpa [Set.encard_univ] using Set.encard_image_le f Set.univ

/-- The parameters may themselves depend on the multipliers.
Absolute values ensure that the actual perturbation factors are positive. -/
theorem parameterCount {I J P : Type*} [Fintype I] [Fintype J]
    (x : P → ℝ) (hx : AlgebraicIndependent ℚ x)
    (pair : Bool × I → P) (hd : Function.Injective pair)
    (v : J → ℝ) (h : ∀ i, |x (pair (true,i))| / |x (pair (false,i))| ∈
      IntermediateField.adjoin ℚ (Set.range v)) :
    Fintype.card I ≤ Fintype.card J := by
  let y := x ∘ pair
  let b (i : I) := y (false,i)
  let S := Set.range v ∪ Set.range b
  let M := matroid ℚ ℝ
  have hi := hx.comp pair hd
  have ind : M.Indep (Set.range y) := matroid_indep_iff.mpr hi.to_subtype_range
  have inside : Set.range y ⊆ M.closure S := by
    rintro _ ⟨⟨t,i⟩,rfl⟩
    apply rationalInClosure
    let K := IntermediateField.adjoin ℚ S
    have hb : b i ∈ K := IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i,rfl⟩)
    cases t
    · exact hb
    have ha : |b i| ∈ K := by
      rcases le_total 0 (b i) with pos|neg
      · rwa [abs_of_nonneg pos]
      · rw [abs_of_nonpos neg]
        exact neg_mem hb
    have hr : |y (true,i)| / |b i| ∈ K :=
      IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left (h i)
    have hm := mul_mem hr ha
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr (hi.ne_zero (false,i)))] at hm
    rcases le_total 0 (y (true,i)) with pos|neg
    · rwa [abs_of_nonneg pos] at hm
    · rw [abs_of_nonpos neg] at hm
      simpa using neg_mem hm
  have le := ind.encard_le_eRk_of_subset inside
  rw [M.eRk_closure_eq, hi.injective.encard_range] at le
  have low := le.trans ((M.eRk_le_encard _).trans
    ((Set.encard_union_le _ _).trans (add_le_add (rng v) (rng b))))
  have key : 2 * Fintype.card I ≤ Fintype.card J + Fintype.card I := by
    simp [Fintype.card_prod] at low
    exact_mod_cast low
  omega

end RotaRectangular
