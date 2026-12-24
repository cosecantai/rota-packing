module

public import RotaRectangular.Packing.Budget

/-! Elementary finite probabilities, including a finite union bound and
the exponential Markov bound. All random variables are explicit maps. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

/-- Real indicator of a proposition. -/
def bit (p : Prop) : ℝ := by classical exact if p then 1 else 0

@[simp] theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
@[simp] theorem bit_no {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]

theorem bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · rw [bit_yes hp,bit_yes (h hp)]
  · rw [bit_no hp]; exact bit_nn _

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p <;> simp [hp]

structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace Law

variable {Ω : Type*} [Fintype Ω] (P : Law Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ ω, P.w ω * f ω

def pr (A : Ω → Prop) := P.mean fun ω => bit (A ω)

@[simp] theorem mean_const (a : ℝ) : P.mean (fun _ => a) = a := by
  rw [mean,← sum_mul,P.total,one_mul]

theorem mean_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : P.mean f ≤ P.mean g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nn _)

theorem mean_nn {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.mean f :=
  (P.mean_const 0).symm.trans_le (P.mean_mono h)

theorem mean_add (f g : Ω → ℝ) :
    P.mean (fun ω => f ω + g ω) = P.mean f + P.mean g := by
  simp [mean,mul_add,sum_add_distrib]

theorem mean_sub (f g : Ω → ℝ) :
    P.mean (fun ω => f ω - g ω) = P.mean f - P.mean g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem mean_scale (a : ℝ) (f : Ω → ℝ) :
    P.mean (fun ω => a * f ω) = a * P.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => mul_left_comm _ _ _

theorem mean_mul (f : Ω → ℝ) (a : ℝ) :
    P.mean (fun ω => f ω * a) = P.mean f * a := by
  simp [mean,sum_mul,mul_assoc]

theorem mean_sum {I : Type*} (S : Finset I) (f : I → Ω → ℝ) :
    P.mean (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, P.mean (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem pr_nn (A : Ω → Prop) : 0 ≤ P.pr A := P.mean_nn (fun _ => bit_nn _)

theorem pr_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : P.pr A ≤ P.pr B :=
  P.mean_mono (fun ω => bit_mono (h ω))

theorem pr_le_one (A : Ω → Prop) : P.pr A ≤ 1 := by
  refine le_trans (P.mean_mono (g := fun _ => 1) ?_) (P.mean_const _).le
  intro ω
  unfold bit
  split <;> norm_num

theorem union_bound {I : Type*} (S : Finset I) (f : I → Ω → Prop)
    {A : Ω → Prop} (cover : ∀ ω, A ω → ∃ i ∈ S, f i ω) :
    P.pr A ≤ ∑ i ∈ S, P.pr (f i) := by
  unfold pr
  rw [← P.mean_sum S (fun i ω => bit (f i ω))]
  apply P.mean_mono
  intro ω
  by_cases ha : A ω
  · obtain ⟨i,hi,hf⟩ := cover ω ha
    rw [bit_yes ha,← bit_yes hf]
    exact single_le_sum (fun j _ => bit_nn (f j ω)) hi
  · rw [bit_no ha]
    exact sum_nonneg (fun _ _ => bit_nn _)

theorem union_two {A B C : Ω → Prop} (cover : ∀ ω, A ω → B ω ∨ C ω) :
    P.pr A ≤ P.pr B + P.pr C := by
  unfold pr
  rw [← mean_add]
  apply P.mean_mono
  intro ω
  by_cases ha : A ω
  · rcases cover ω ha with h|h
    · rw [bit_yes ha,bit_yes h]; exact le_add_of_nonneg_right (bit_nn _)
    · rw [bit_yes ha,bit_yes h]; exact le_add_of_nonneg_left (bit_nn _)
  · rw [bit_no ha]
    exact add_nonneg (bit_nn _) (bit_nn _)

theorem exists_good {A : Ω → Prop} (low : P.pr A < 1) : ∃ ω, P.w ω ≠ 0 ∧ ¬ A ω := by
  obtain ⟨ω,hw,h⟩ := choose_small P.w P.nn P.total (fun ω => bit (A ω)) low
  exact ⟨ω,hw,fun ha => h.ne (bit_yes ha)⟩

theorem markov {f : Ω → ℝ} {A : Ω → Prop} {a : ℝ}
    (pos : 0 < a) (nn : ∀ ω, 0 ≤ f ω) (hit : ∀ ω, A ω → a ≤ f ω) :
    P.pr A ≤ P.mean f / a := by
  rw [le_div_iff₀ pos,pr,← mean_mul]
  apply P.mean_mono
  intro ω
  by_cases ha : A ω
  · rw [bit_yes ha,one_mul]; exact hit ω ha
  · rw [bit_no ha,zero_mul]; exact nn _

theorem exp_markov {f : Ω → ℝ} {A : Ω → Prop} {a : ℝ}
    (hit : ∀ ω, A ω → a ≤ f ω) :
    P.pr A ≤ P.mean (fun ω => Real.exp (f ω)) * Real.exp (-a) := by
  rw [Real.exp_neg,← div_eq_mul_inv]
  exact P.markov (Real.exp_pos _) (fun _ => (Real.exp_pos _).le)
    (fun ω h => Real.exp_le_exp.mpr (hit ω h))

theorem restricted_exp {f : Ω → ℝ} {A B : Ω → Prop} {a : ℝ}
    (hit : ∀ ω, A ω → B ω ∧ a ≤ f ω) :
    P.pr A ≤ P.mean (fun ω => bit (B ω) * Real.exp (f ω)) * Real.exp (-a) := by
  rw [Real.exp_neg,← div_eq_mul_inv]
  refine P.markov (Real.exp_pos _) (fun _ => mul_nonneg (bit_nn _) (Real.exp_pos _).le) ?_
  intro ω h
  rw [bit_yes (hit ω h).1,one_mul]
  exact Real.exp_le_exp.mpr (hit ω h).2

end Law
end RotaPacking
