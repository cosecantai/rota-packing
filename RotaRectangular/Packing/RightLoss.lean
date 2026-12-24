module

public import RotaRectangular.Packing.Moment
public import RotaRectangular.Packing.Designated

/-! The distinct-row count in Section 9.2. Conditional probabilities are
used at a single designated cell in each row and may depend on the past.
No independence is assumed among cells of a row. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking.Tuples

variable {I A Ω : Type*} [Inhabited A] [DecidableEq A] [Fintype A] [Fintype Ω]
  {n t : ℕ} {K : Kernel n A} {f : Fin t → I} {p : I → Fin n → ℝ}
  {v u e a b : ℝ}

def simultaneous (f : Fin t → I) (E : I → Fin n → Path n A → A → Prop) (a : Path n A) :=
  ∃ g : Fin t → Fin n, Function.Injective g ∧
    ∀ i, E (f i) (g i) (take (g i) a) (get a (g i))

theorem simultaneous_bound (f : Fin t → I) (E : I → Fin n → Path n A → A → Prop)
    (nn : ∀ x j, 0 ≤ p x j) (budget : ∀ i, ∑ j, p (f i) j ≤ v)
    (rate : ∀ i (j : Fin n) a, (law K).w a ≠ 0 →
      (K j (take j a)).pr (E (f i) j (take j a)) ≤ p (f i) j) :
    (law K).pr (simultaneous f E) ≤ v^t := by
  let B (g : Fin t → Fin n) (a : Path n A) :=
    Function.Injective g ∧ ∀ i, E (f i) (g i) (take (g i) a) (get a (g i))
  have each (g : Fin t → Fin n) (_ : g ∈ univ) : (law K).pr (B g) ≤ ∏ i, p (f i) (g i) := by
    by_cases good : Function.Injective g
    · refine ((law K).pr_mono (fun _ h => h.2)).trans ?_
      exact designated good (fun i => nn (f i) (g i)) (fun i => E (f i) (g i))
        (fun i => rate i (g i))
    · have none (a : Path n A) : ¬ B g a := fun h => good h.1
      simp only [Law.pr,bit_no (none _),Law.mean_const]
      exact prod_nonneg fun _ _ => nn _ _
  refine ((law K).union_bound univ B (fun a ⟨g,h⟩ => ⟨g,mem_univ _,h⟩)).trans
    ((sum_le_sum each).trans ?_)
  rw [← Fintype.prod_sum (κ:=fun _ : Fin t => Fin n) (fun i => p (f i))]
  simpa using prod_le_prod₀ (s:=univ) (fun i _ => sum_nonneg (fun _ _ => nn (f i) _))
    (fun i _ => budget i)

theorem local_loss (Q : Law Ω) (K : Ω → Kernel n A) (f : Fin t → I)
    (S : Ω → Prop) (E : Ω → I → Fin n → Path n A → A → Prop)
    (nn : ∀ x j, 0 ≤ p x j) (nv : 0 ≤ v)
    (budget : ∀ i, ∑ j, p (f i) j ≤ v)
    (survive : Q.pr S ≤ u)
    (rate : ∀ ω, Q.w ω ≠ 0 → S ω → ∀ i (j : Fin n) a, (law (K ω)).w a ≠ 0 →
      (K ω j (take j a)).pr (E ω (f i) j (take j a)) ≤ p (f i) j) :
    (Q.joint (fun ω => law (K ω))).pr
      (fun a => S a.1 ∧ simultaneous f (E a.1) a.2) ≤ u * v^t := by
  rw [Law.pr,Law.mean_joint]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right survive (pow_nonneg nv t))
  rw [Law.pr,← Law.mean_mul]
  apply Q.mean_le
  intro ω hit
  by_cases ok : S ω
  · simpa [ok,Law.pr] using simultaneous_bound f (E ω) nn budget (rate ω hit ok)
  · simp [ok]

variable [Fintype I] [DecidableEq I] {P : Law Ω} {D : Finset I}
  {lost : Ω → Finset I} {cause : Ω → I → Fin n} {success : Ω → Prop}

theorem right_loss (pa : 0 < a) (nb : 0 ≤ b) (nu : 0 ≤ u) (nv : 0 ≤ v) (ne : 0 ≤ e)
    (mass : ∀ ω, P.w ω ≠ 0 → success ω →
      lost ω ⊆ D ∧ limited (lost ω) (cause ω) b ∧ a + (t:ℝ) * b ≤ (lost ω).card)
    (compared : ∀ f : Fin t → I, (∀ i, f i ∈ D) → Function.Injective f →
      P.pr (fun ω => success ω ∧ fits (lost ω) (cause ω) ∅ f) ≤ 2 * (u * v^t) + e) :
    P.pr success ≤ ((D.card:ℝ)/a)^t * (2 * (u * v^t) + e) := by
  have nn : 0 ≤ 2 * (u * v^t) + e := by positivity
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos pa t),mul_comm]
  exact labelled_tail pa.le nb nn mass compared

end RotaPacking.Tuples
