module

public import RotaRectangular.Packing.Distinct

/-! Ordered moments with and without labels, taking a union over a fixed
set of indices while allowing the label of an index to depend on the outcome. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Tuples

variable {I K Ω : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] [Fintype Ω]
  {D : Finset I} {L : Ω → Finset I} {c : Ω → I → K} {t : ℕ} {a b p : ℝ}
  {P : Law Ω} {A : Ω → Prop}

omit [DecidableEq I] in
theorem all_count (D : Finset I) (t : ℕ) :
    (∑ f : Fin t → I, bit (∀ i, f i ∈ D)) = (D.card:ℝ)^t := by
  have eq (f : Fin t → I) : bit (∀ i, f i ∈ D) = ∏ i, bit (f i ∈ D) := by
    by_cases h : ∀ i, f i ∈ D
    · simp [h]
    · rw [bit_no h]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (bit_no hi)).symm
  have single : ∑ i : I, bit (i ∈ D) = D.card := by
    calc
      _ = ∑ i ∈ D, bit (i ∈ D) := (sum_subset (subset_univ D) (fun _ _ h => bit_no h)).symm
      _ = _ := by
        rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun _ h => bit_yes h)]
        simp
  simp_rw [eq]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin t => I) (fun _ i => bit (i ∈ D))]
  simp [single]

theorem labelled_tail (na : 0 ≤ a) (nb : 0 ≤ b) (np : 0 ≤ p)
    (mass : ∀ ω, P.w ω ≠ 0 → A ω →
      L ω ⊆ D ∧ limited (L ω) (c ω) b ∧ a + (t:ℝ) * b ≤ (L ω).card)
    (upper : ∀ f : Fin t → I, (∀ i, f i ∈ D) → Function.Injective f →
      P.pr (fun ω => A ω ∧ fits (L ω) (c ω) ∅ f) ≤ p) :
    a^t * P.pr A ≤ (D.card:ℝ)^t * p := by
  let B (f : Fin t → I) (ω : Ω) := A ω ∧ fits (L ω) (c ω) ∅ f
  have low : a^t * P.pr A ≤ ∑ f, P.pr (B f) := by
    rw [Law.pr,← Law.mean_scale]
    simp only [Law.pr]
    rw [← P.mean_sum univ (fun f a => bit (B f a))]
    apply Law.mean_le
    intro ω hit
    by_cases h : A ω
    · obtain ⟨_,cap,sz⟩ := mass ω hit h
      simpa [B,h] using lower cap nb na sz
    · rw [bit_no h,mul_zero]
      exact sum_nonneg fun _ _ => bit_nn _
  rw [← all_count D t,sum_mul]
  refine low.trans (sum_le_sum fun f _ => ?_)
  by_cases ok : (∀ i, f i ∈ D) ∧ Function.Injective f
  · rw [bit_yes ok.1,one_mul]
    exact upper f ok.1 ok.2
  · have none : P.pr (B f) = 0 := by
      refine Eq.trans ?_ (P.mean_const 0)
      apply P.mean_congr
      intro ω hit
      apply bit_no
      rintro ⟨h,fit⟩
      exact ok ⟨fun i => (mass ω hit h).1 (fit.2 i).1,fits_injective fit⟩
    rw [none]
    exact mul_nonneg (bit_nn _) np

theorem fixed_tail (pa : 0 < a) (np : 0 ≤ p)
    (mass : ∀ ω, P.w ω ≠ 0 → A ω → L ω ⊆ D ∧ a + t ≤ (L ω).card)
    (upper : ∀ U ⊆ D, U.card = t → P.pr (fun ω => A ω ∧ U ⊆ L ω) ≤ p^t) :
    P.pr A ≤ (D.card * p / a)^t := by
  rw [div_pow,mul_pow,le_div_iff₀ (pow_pos pa t),mul_comm]
  refine labelled_tail (L:=L) (c:=fun _ => id) pa.le zero_le_one (pow_nonneg np t) ?_ ?_
  · intro ω hit h
    exact ⟨(mass ω hit h).1,identity _,by rw [mul_one]; exact (mass ω hit h).2⟩
  · intro f inside inj
    have sub : univ.image f ⊆ D := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact inside i
    refine (P.pr_mono ?_).trans (upper _ sub (by simp [card_image_of_injective _ inj]))
    rintro ω ⟨h,fit⟩
    refine ⟨h,?_⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (fit.2 i).1

end RotaPacking.Tuples
