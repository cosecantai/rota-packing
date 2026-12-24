module

public import RotaRectangular.Packing.Tracking

/-! Scalar and matrix tails under predictable guards. A good history
through the endpoint is required only in the event being bounded. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound RotaPacking.Norm

namespace RotaPacking.Seq

variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
  {μ v L V z γ : ℝ}

theorem idle (P : Law A) (m : 0 ≤ μ) (n : 0 ≤ v) : Scalar P 0 μ v L := by
  intro θ _
  simp only [Pi.zero_apply,mul_zero,Real.exp_zero,Law.mean_const,Real.one_le_exp_iff]
  positivity

theorem still (P : Law A) (n : 0 ≤ v) : Rect P (0 : A → Matrix X Y ℝ) μ v L := by
  have avg : average P (0 : A → Matrix X Y ℝ) = 0 := by ext; simp [average]
  refine ⟨by rw [avg]; exact Norm.zero (sq_nonneg _),?_,?_,?_⟩
  · intro a; rw [centered,avg,sub_zero,Pi.zero_apply]; exact Norm.zero (sq_nonneg _)
  · intro w; simpa using mul_nonneg n (dot_nn w)
  · intro w; simpa using mul_nonneg n (dot_nn w)

namespace Track

variable [Inhabited A] [DecidableEq A] {n T s : ℕ} {K : Kernel n A}
  {U : Path n A → Prop} {H : Check n A} {G : Acts n A Prop}

theorem scalar {F : Path n A → ℕ → ℝ} {D : Acts n A ℝ} (w : Track K s T U F H G D γ)
    (μ v : ℕ → ℝ) (vn : 0 ≤ V) (lp : 0 < L) (zp : 0 < z)
    (mn : ∀ t < T, 0 ≤ μ t) (nn : ∀ t < T, 0 ≤ v t)
    (bound : ∀ i : Fin n, i.val < T → s ≤ i.val → ∀ a, H i a →
      Scalar (K i.val a) (D i a) (μ i.val) (v i.val) L)
    (sum : ∑ t ∈ range T, v t ≤ V) :
    (law K).pr (fun a => U a ∧
      (∑ t ∈ range T, μ t) + radius V L z ≤ |F a T - F a s|) ≤
      T*γ + 2*Real.exp (-z) := by
  classical
  apply w.transfer (fun x => (∑ t ∈ range T, μ t) + radius V L z ≤ |x|)
  refine Seq.scalar K _ μ v w.finish vn lp zp ?_ sum
  intro t ht a
  have lt := ht.trans_le w.finish
  rw [stopped,dite_eq_left lt]
  split
  · next h => exact bound ⟨t,lt⟩ ht h.1 a h.2
  · exact idle _ (mn t ht) (nn t ht)

theorem matrix [DecidableEq X] [DecidableEq Y]
    {F : Path n A → ℕ → Matrix X Y ℝ} {D : Acts n A (Matrix X Y ℝ)}
    (w : Track K s T U F H G D γ)
    (μ v : ℕ → ℝ) (vn : 0 ≤ V) (lp : 0 < L) (zp : 0 < z)
    (mn : ∀ t < T, 0 ≤ μ t) (nn : ∀ t < T, 0 ≤ v t)
    (bound : ∀ i : Fin n, i.val < T → s ≤ i.val → ∀ a, H i a →
      Rect (K i.val a) (D i a) (μ i.val) (v i.val) L)
    (sum : ∑ t ∈ range T, v t ≤ V) :
    (law K).pr (fun a => U a ∧ ¬ controls (F a T - F a s)
      (((∑ t ∈ range T, μ t) + radius V L z)^2)) ≤
      T*γ + ((Fintype.card X:ℝ) + Fintype.card Y) * Real.exp (-z) := by
  classical
  apply w.transfer (fun x => ¬ controls x (((∑ t ∈ range T, μ t) + radius V L z)^2))
  refine Seq.rectangular K _ μ v w.finish vn lp zp mn ?_ sum
  intro t ht a
  have lt := ht.trans_le w.finish
  rw [stopped,dite_eq_left lt]
  split
  · next h => exact bound ⟨t,lt⟩ ht h.1 a h.2
  · exact still _ (nn t ht)

end Track
end RotaPacking.Seq
