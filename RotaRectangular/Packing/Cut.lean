module

public import RotaRectangular.Packing.NearTail

/-! A Euclidean operator bound gives the cut estimate on every pair of
subsets, with the token subset expressed in the original alphabet. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound
open RotaPacking.Walk (flat)

namespace RotaPacking.Norm

variable {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {r J : ℝ}

omit [Fintype Y] in
theorem bit_sum_over (S : Finset X) (f : X → ℝ) :
    ∑ x, bit (x ∈ S) * f x = ∑ x ∈ S, f x := by
  classical
  have eq (x) : bit (x ∈ S) * f x = if x ∈ S then f x else 0 := by
    by_cases h : x ∈ S <;> simp [h]
  simp_rw [eq]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem cut (bd : controls M (r^2)) (nr : 0 ≤ r) (S : Finset X) (Z : Finset Y) :
    ∑ x ∈ S, ∑ y ∈ Z, M x y ≤ r * Real.sqrt ((S.card:ℝ)*Z.card) := by
  let v (x : X) := bit (x ∈ S)
  let w (y : Y) := bit (y ∈ Z)
  have nv : v ⬝ᵥ v = S.card := by
    rw [dotProduct,show v = fun x => bit (x ∈ S) from rfl,bit_sum_over]
    exact (sum_congr rfl (fun _ hx => bit_yes hx)).trans (by simp)
  have nw : w ⬝ᵥ w = Z.card := by
    rw [dotProduct,show w = fun y => bit (y ∈ Z) from rfl,bit_sum_over]
    exact (sum_congr rfl (fun _ hy => bit_yes hy)).trans (by simp)
  have eq : v ⬝ᵥ (M *ᵥ w) = ∑ x ∈ S, ∑ y ∈ Z, M x y := by
    unfold v
    rw [dotProduct,bit_sum_over]
    apply sum_congr rfl
    intro x _
    rw [mulVec,dotProduct_comm,dotProduct]
    exact bit_sum_over Z (fun y => M x y)
  rw [← eq,Real.sqrt_mul (by positivity),mul_left_comm]
  apply bilinear _ _ (Real.sqrt_nonneg _) (by positivity)
  · rw [nv,Real.sq_sqrt (by positivity)]
  · rw [mul_pow,Real.sq_sqrt (by positivity),← nw]
    exact bd w

theorem mixing (bd : controls (M - flat X Y J) (r^2)) (nr : 0 ≤ r)
    (S : Finset X) (Z : Finset Y) :
    ∑ x ∈ S, ∑ y ∈ Z, M x y ≤
      J*S.card*Z.card + r * Real.sqrt ((S.card:ℝ)*Z.card) := by
  have h := cut bd nr S Z
  simp only [Matrix.sub_apply,flat,of_apply,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith

theorem reindex {U : Type*} [DecidableEq U] (A : Matrix X U ℝ)
    {g : Y → U} (inj : Function.Injective g)
    (bd : controls (A.submatrix id g - flat X Y J) (r^2)) (nr : 0 ≤ r)
    (S : Finset X) (Z : Finset U) (sub : Z ⊆ univ.image g) :
    ∑ x ∈ S, ∑ y ∈ Z, A x y ≤
      J*S.card*Z.card + r * Real.sqrt ((S.card:ℝ)*Z.card) := by
  classical
  let W := univ.filter (fun y => g y ∈ Z)
  have eq : W.image g = Z := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub h)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  rw [← eq,card_image_of_injective _ inj]
  simp_rw [sum_image inj.injOn]
  exact mixing bd nr S W

end RotaPacking.Norm
