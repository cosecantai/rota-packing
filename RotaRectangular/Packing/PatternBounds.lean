module

public import RotaRectangular.Packing.PatternLaw

/-! Tail estimates used in fixing a hole pattern. A single bounded
weighted sum covers both overlaps and the total proposal budget. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Late

namespace RotaPacking.Design

variable {Ω X : Type*} [Fintype Ω] [DecidableEq X] {P : Law Ω}
  {S : Ω → Finset X} {D T : Finset X} {p w : X → ℝ} {b z e : ℝ}

theorem weighted_tail (h : Marks P S p D) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (sub : T ⊆ D) (bound : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ b) (pos : 0 < b) :
    P.Fails (rare z) (fun ω => mass w (T ∩ S ω) ≤ 2*(∑ x ∈ T, p x*w x) + 8*z*b) := by
  let v (x : X) := w x / b
  let a := ∑ x ∈ T, p x * v x
  have eq : a = (∑ x ∈ T, p x * w x) / b := by simp [a,v,mul_div_assoc,sum_div]
  have rangeV (x : X) (hx : x ∈ T) : 0 ≤ v x ∧ v x ≤ 1 :=
    ⟨div_nonneg (bound x hx).1 pos.le,(div_le_one pos).mpr (bound x hx).2⟩
  have scale (x : X) (hx : x ∈ T) : |v x| ≤ 1 := by
    rw [abs_of_nonneg (rangeV x hx).1]
    exact (rangeV x hx).2
  have var : ∑ x ∈ T, p x * (v x)^2 ≤ a := by
    apply sum_le_sum
    intro x hx
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (rangeV x hx).1 (rangeV x hx).2) (hp x).1
  unfold Law.Fails
  refine (h.weighted hp sub v scale (c:=a+8*z) ?_).trans ?_
  · intro ω big
    have high := lt_of_not_ge big
    have scaled : mass v (T ∩ S ω) = mass w (T ∩ S ω) / b := by simp [v,mass,sum_div]
    change a+8*z+a ≤ _
    rw [scaled,eq,le_div_iff₀ pos]
    field_simp
    linarith
  · rw [rare,Real.exp_le_exp]
    linarith

theorem upper_tail (h : Marks P S p D) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (sub : T ⊆ D) :
    P.Fails (rare z) (fun ω => ((T ∩ S ω).card:ℝ) ≤ 2*mass p T + 8*z) := by
  simpa [mass] using weighted_tail (w:=fun _ => 1) (z:=z) h hp sub
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) one_pos

theorem relative_tail (h : Marks P S p D) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (sub : T ⊆ D) (nn : 0 ≤ e) (small : e ≤ 1)
    (large : 40*z ≤ e^2 * mass p T) (hz : 1 ≤ z) :
    P.Fails (rare z) (fun ω => |hits T (S ω) - mass p T| ≤ e * mass p T) := by
  unfold Law.Fails
  refine (P.pr_mono ?_).trans ((h.relative_count hp sub nn small).trans ?_)
  · exact fun _ no => le_of_not_ge no
  have two : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  refine (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,rare,Real.exp_le_exp]
  linarith

end RotaPacking.Design
