module

public import RotaRectangular.Packing.Law

/-! Independent finite marks, with arbitrary inclusion probabilities.
A mixed moment retains an exact factor for the presence of prescribed
witnesses while tilting the other marks. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

variable {E : Type*} [DecidableEq E] [Fintype E] {Ω : Type*} [Fintype Ω]

def coinWeight (p : E → ℝ) (U : Finset E) : ℝ :=
  (∏ e ∈ U, p e) * ∏ e ∈ Uᶜ, (1 - p e)

def coins (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) : Law (Finset E) where
  w := coinWeight p
  nn := fun _ => mul_nonneg (prod_nonneg (fun e _ => (hp e).1))
    (prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2)
  total := by
    unfold coinWeight
    rw [← Fintype.prod_add p (fun e => 1 - p e)]
    simp

/-- All inclusion moments on D have the independent product law.
This allows a larger sample space to carry additional variables. -/
def Marks (P : Law Ω) (X : Ω → Finset E) (p : E → ℝ) (D : Finset E) :=
  ∀ U ⊆ D, P.pr (fun ω => U ⊆ X ω) = ∏ e ∈ U, p e

theorem coins_marks (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) :
    Marks (coins p hp) id p univ := by
  intro U _
  let q (e : E) := if e ∈ U then (0 : ℝ) else 1 - p e
  have term (S : Finset E) : coinWeight p S * bit (U ⊆ S) =
      (∏ e ∈ S, p e) * ∏ e ∈ Sᶜ, q e := by
    by_cases h : U ⊆ S
    · rw [bit_yes h,mul_one,coinWeight]
      congr 1
      exact prod_congr rfl fun e he =>
        (ite_eq_right (fun hh : e ∈ U => mem_compl.mp he (h hh))).symm
    · obtain ⟨e,he,hn⟩ := not_subset.mp h
      rw [bit_no h, mul_zero, prod_eq_zero (f := q) (mem_compl.mpr hn)
        (show q e = 0 from ite_eq_left he),mul_zero]
  change (∑ S, coinWeight p S * bit (U ⊆ S)) = _
  simp_rw [term]
  rw [← Fintype.prod_add p q]
  have eq (e : E) : p e + q e = if e ∈ U then p e else 1 := by
    unfold q
    split <;> ring
  simp_rw [eq]
  rw [prod_ite_mem,univ_inter]

namespace Marks

variable {P : Law Ω} {X : Ω → Finset E} {p : E → ℝ} {D T U : Finset E}

omit [Fintype E] [DecidableEq E] in
theorem restrict (h : Marks P X p D) {V : Finset E} (sub : V ⊆ D) :
    Marks P X p V := fun _ hs => h _ (hs.trans sub)

omit [Fintype E] in
theorem moment (h : Marks P X p D) (t : E → ℝ)
    (u : U ⊆ D) (s : T ⊆ D) (dis : Disjoint U T) :
    P.mean (fun ω => bit (U ⊆ X ω) * Real.exp (mass t (T ∩ X ω))) =
      (∏ e ∈ U, p e) * ∏ e ∈ T, (1 + p e * (Real.exp (t e) - 1)) := by
  induction T using Finset.induction_on generalizing U with
  | empty =>
    simpa [mass,Law.pr] using h U u
  | @insert e T ne ih =>
    have ed := s (mem_insert_self ..)
    have ts := (subset_insert e T).trans s
    have eu : e ∉ U := fun he => disjoint_left.mp dis he (mem_insert_self ..)
    have dt : Disjoint U T := dis.mono_right (subset_insert _ _)
    have de : Disjoint (insert e U) T := disjoint_insert_left.mpr ⟨ne,dt⟩
    have calc1 (ω : Ω) : bit (U ⊆ X ω) * Real.exp (mass t (insert e T ∩ X ω)) =
        bit (U ⊆ X ω) * Real.exp (mass t (T ∩ X ω)) +
        (Real.exp (t e) - 1) *
        (bit (insert e U ⊆ X ω) * Real.exp (mass t (T ∩ X ω))) := by
      by_cases he : e ∈ X ω
      · rw [insert_inter_of_mem he,show (insert e U ⊆ X ω) = (U ⊆ X ω) by
          simp [insert_subset_iff,he]]
        unfold mass
        rw [sum_insert (fun hh => ne (mem_inter.mp hh).1),Real.exp_add]
        ring
      · rw [insert_inter_of_notMem he,bit_no (fun sub : insert e U ⊆ X ω => he (sub (mem_insert_self ..)))]
        ring
    simp_rw [calc1]
    rw [P.mean_add,P.mean_scale,ih u ts dt,ih (insert_subset ed u) ts de,
      prod_insert eu,prod_insert ne]
    ring

omit [Fintype E] in
theorem moment_le (h : Marks P X p D) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (t : E → ℝ)
    (u : U ⊆ D) (s : T ⊆ D) (dis : Disjoint U T) :
    P.mean (fun ω => bit (U ⊆ X ω) * Real.exp (mass t (T ∩ X ω))) ≤
      (∏ e ∈ U, p e) * Real.exp (∑ e ∈ T, p e * (Real.exp (t e) - 1)) := by
  rw [h.moment t u s dis,Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun e _ => (hp e).1))
  apply prod_le_prod₀
  · intro e _
    linarith [(hp e).2,mul_nonneg (hp e).1 (Real.exp_pos (t e)).le]
  · intro e _
    rw [add_comm]
    exact Real.add_one_le_exp _

omit [Fintype E] in
theorem constant_moment {q : ℝ} (h : Marks P X (fun _ => q) D)
    (hq : 0 ≤ q ∧ q ≤ 1) (t : ℝ)
    (u : U ⊆ D) (s : T ⊆ D) (dis : Disjoint U T) :
    P.mean (fun ω => bit (U ⊆ X ω) * Real.exp (hits T (X ω) * t)) ≤
      q ^ U.card * Real.exp (T.card * (q * (Real.exp t - 1))) := by
  simpa [mass,hits] using h.moment_le (fun _ => hq) (fun _ => t) u s dis

end Marks
end RotaPacking
