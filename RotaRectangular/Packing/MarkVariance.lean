module

public import RotaRectangular.Packing.SampleTail
public import RotaRectangular.Packing.Collision

/-! Conditional means and variances of counts of unmarked tokens,
given that a fixed set of prescribed tokens was not marked. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Marks

variable {Y Ω : Type*} [Fintype Ω] [DecidableEq Y]
  {P : Law Ω} {X : Ω → Finset Y} {q : ℝ} {D T S : Finset Y}

theorem condition (h : Marks P X (fun _ => q) D) (pos : 0 < q) (sub : S ⊆ D) :
    Marks (P.cond (fun a => S ⊆ X a)) X (fun _ => q) (D \ S) := by
  intro U hu
  have ud := hu.trans sdiff_subset
  have dis : Disjoint S U := disjoint_left.mpr fun _ hs hx => (mem_sdiff.mp (hu hx)).2 hs
  have ps : 0 < P.pr (fun a => S ⊆ X a) := by rw [h S sub,prod_const]; positivity
  apply mul_left_cancel₀ ps.ne'
  rw [Law.cond_pr,h S sub,← prod_union dis,← h _ (union_subset sub ud)]
  exact P.pr_eq _ _ (fun _ _ => union_subset_iff.symm)

omit [DecidableEq Y] in
theorem first (h : Marks P X (fun _ => q) D) {x : Y} (hx : x ∈ D) :
    P.mean (fun a => bit (x ∈ X a)) = q := by
  simpa [Law.pr] using h {x} (singleton_subset_iff.mpr hx)

theorem pair (h : Marks P X (fun _ => q) D) {x y : Y} (hx : x ∈ D)
    (hy : y ∈ D) (ne : x ≠ y) :
    P.mean (fun a => bit (x ∈ X a) * bit (y ∈ X a)) = q * q := by
  simpa [Law.pr,insert_subset_iff,bit_and,ne,sq] using
    h {x,y} (insert_subset hx (singleton_subset_iff.mpr hy))

theorem expected (h : Marks P X (fun _ => q) D) (sub : T ⊆ D) :
    P.mean (fun a => hits T (X a)) = T.card * q := by
  simp only [hits,← bit_sum]
  rw [P.mean_sum T (fun i a => bit (i ∈ X a))]
  exact (sum_congr rfl (fun _ hi => h.first (sub hi))).trans (by simp)

theorem variance (h : Marks P X (fun _ => q) D) (upper : q ≤ 1)
    (sub : T ⊆ D) :
    P.mean (fun a => (hits T (X a) - T.card * q)^2) ≤ T.card := by
  let B (i : Y) (a : Ω) := bit (i ∈ X a)
  have cross (x : Y) (hx : x ∈ T) (y : Y) (hy : y ∈ T) :
      P.mean (fun a => (B x a - q) * (B y a - q)) ≤ if y = x then 1 else 0 := by
    have first_x : P.mean (B x) = q := h.first (sub hx)
    have first_y : P.mean (B y) = q := h.first (sub hy)
    simp only [sub_mul,mul_sub,Law.mean_sub,Law.mean_mul,Law.mean_scale,Law.mean_const]
    rw [first_x,first_y]
    by_cases he : x = y
    · subst y
      have sq (a) : B x a * B x a = B x a := by
        unfold B
        by_cases m : x ∈ X a <;> simp [m]
      simp only [sq,first_x,↓reduceIte]
      linarith [sq_nonneg q]
    · rw [show P.mean (fun a => B x a * B y a) = _ from h.pair (sub hx) (sub hy) he,
        ite_eq_right (Ne.symm he)]
      linarith
  have eq (a : Ω) : (hits T (X a) - T.card * q)^2 =
      ∑ x ∈ T, ∑ y ∈ T, (B x a - q) * (B y a - q) := by
    rw [sq]
    simp only [← mul_sum,← sum_mul]
    simp [sum_sub_distrib,B,bit_sum,hits]
  simp_rw [eq]
  rw [P.mean_sum T (fun x a => ∑ y ∈ T, (B x a - q) * (B y a - q))]
  calc
    _ ≤ ∑ _x ∈ T, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      rw [P.mean_sum T (fun y a => (B x a - q) * (B y a - q))]
      simpa [hx] using sum_le_sum (s:=T) (cross x hx)
    _ = _ := by simp

end RotaPacking.Marks
