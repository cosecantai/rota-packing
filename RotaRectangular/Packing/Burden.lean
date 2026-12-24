module

public import RotaRectangular.Packing.Tails
public import RotaRectangular.Packing.Kernel

/-! Exponential moments from joint deletion bounds through a fixed
order. We may select any subfamily of that size before expanding. This
works at fixed cutoff as well as logarithmic cutoff. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

structure Burden {Ω I : Type*} [Fintype Ω] (P : Law Ω) (D : Finset I)
    (Z : Ω → Finset I) (p : ℝ) (k : ℕ) : Prop where
  nn : 0 ≤ p
  sub : ∀ a, Z a ⊆ D
  joint : ∀ T ⊆ D, T.card ≤ k → P.pr (fun a => T ⊆ Z a) ≤ p ^ T.card

namespace Burden

variable {Ω I : Type*} [Fintype Ω] {P : Law Ω} {D : Finset I}
  {Z : Ω → Finset I} {p c X : ℝ} {k : ℕ}

theorem shrink (b : Burden P D Z p k) :
    ∃ Y : Ω → Finset I, (∀ a, Y a ⊆ D) ∧
      (∀ T ⊆ D, P.pr (fun a => T ⊆ Y a) ≤ p ^ T.card) ∧
      ∀ a, (Y a).card = min k (Z a).card := by
  choose Y sub card using fun a => exists_subset_card_eq (min_le_right k (Z a).card)
  refine ⟨Y,fun a => (sub a).trans (b.sub a),?_,card⟩
  intro T ht
  by_cases h : T.card ≤ k
  · exact (P.pr_mono (fun a ha => ha.trans (sub a))).trans (b.joint T ht h)
  · have no (a) : ¬ T ⊆ Y a := fun v =>
      h ((card_le_card v).trans ((card a).le.trans (min_le_left ..)))
    simpa [Law.pr,no] using pow_nonneg b.nn T.card

theorem exponential (b : Burden P D Z p k) (hc : 0 ≤ c) :
    P.mean (fun a => Real.exp (c * (min k (Z a).card : ℕ))) ≤
      Real.exp (D.card * (p * (Real.exp c - 1))) := by
  classical
  obtain ⟨Y,sub,joint,card⟩ := b.shrink
  let r := Real.exp c - 1
  have nr : 0 ≤ r := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hc)
  have eq (a) : Real.exp (c * (min k (Z a).card : ℕ)) =
      ∑ T ∈ D.powerset, bit (T ⊆ Y a) * r ^ T.card := by
    have f : D.powerset.filter (fun T => T ⊆ Y a) = (Y a).powerset := by
      ext T
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (sub a),h⟩⟩
    have e : (1 + r) = Real.exp c := by unfold r; ring
    simp_rw [bit,ite_mul,one_mul,zero_mul]
    rw [← sum_filter,f,tilted_sum,e,← Real.exp_nat_mul,card,mul_comm]
  simp_rw [eq]
  rw [Law.mean_sum]
  calc
    _ ≤ ∑ T ∈ D.powerset, (p*r)^T.card := by
      apply sum_le_sum
      intro T ht
      rw [mul_pow,Law.mean_mul]
      exact mul_le_mul_of_nonneg_right (joint T (mem_powerset.mp ht)) (pow_nonneg nr _)
    _ ≤ _ := by
      rw [tilted_sum,Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by have := b.nn; positivity)
      linarith [Real.add_one_le_exp (p*r)]

theorem tail (b : Burden P D Z p k) (hc : 0 ≤ c) :
    P.pr (fun a => k ≤ (Z a).card) ≤
      Real.exp (D.card * (p * (Real.exp c - 1)) - c*k) := by
  have test (a) (hit : k ≤ (Z a).card) :
      c*k ≤ c * (min k (Z a).card : ℕ) := by rw [min_eq_left hit]
  rw [sub_eq_add_neg,Real.exp_add]
  exact (P.exp_markov test).trans (mul_le_mul_of_nonneg_right (b.exponential hc) (Real.exp_pos _).le)

end Burden
end RotaPacking
