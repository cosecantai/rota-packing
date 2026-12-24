module

public import RotaRectangular.Packing.SampleTail

/-! One-coordinate conditioning for finite independent choices. Swapping
a coordinate with a fresh independent draw preserves the joint weights. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Law

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

def uniform (L : Finset A) (h : L.Nonempty) : Law A where
  w a := bit (a ∈ L) * (L.card:ℝ)⁻¹
  nn a := mul_nonneg (bit_nn _) (by positivity)
  total := by
    classical
    rw [← sum_mul,bit_sum,univ_inter,mul_inv_cancel₀]
    exact_mod_cast (card_pos.mpr h).ne'

omit [DecidableEq I] in
theorem uniform_pr [DecidableEq A] {L : Finset A} (h : L.Nonempty) (S : Finset A) :
    (uniform L h).pr (· ∈ S) = ((L ∩ S).card:ℝ) / L.card := by
  rw [← weight_eq_pr,weight]
  change (∑ a ∈ S, bit (a ∈ L) * (L.card:ℝ)⁻¹) = _
  rw [← sum_mul,bit_sum,inter_comm,div_eq_mul_inv]

omit [DecidableEq I] in
theorem uniform_mass {L : Finset A} (h : L.Nonempty) {a : A} (ha : a ∈ L) :
    (uniform L h).w a = (L.card:ℝ)⁻¹ := by simp [uniform,ha]

def exchange (i : I) (p : (I → A) × A) : (I → A) × A :=
  (Function.update p.1 i p.2,p.1 i)

omit [Fintype I] [Fintype A] in
theorem exchange_twice (i : I) : Function.Involutive (@exchange I A _ i) := by
  rintro ⟨a,x⟩
  simp [exchange]

variable (K : I → Law A)

theorem exchange_weight (i : I) (a : I → A) (x : A) :
    (independent K).w (Function.update a i x) * (K i).w (a i) =
      (independent K).w a * (K i).w x := by
  change (∏ j, (K j).w (Function.update a i x j)) * _ = (∏ j, (K j).w (a j)) * _
  rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase univ (fun j => (K j).w (a j))
    (mem_univ i),Function.update_self]
  have eq : (∏ j ∈ univ.erase i, (K j).w (Function.update a i x j)) =
      ∏ j ∈ univ.erase i, (K j).w (a j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eq]
  ring

theorem resample (i : I) (f : (I → A) → ℝ) :
    (independent K).mean f =
      (independent K).mean (fun a => (K i).mean (fun x => f (Function.update a i x))) := by
  let P := independent K
  let g (p : (I → A) × A) := P.w p.1 * (K i).w p.2 * f p.1
  have eq := (Equiv.sum_comp (exchange_twice (A:=A) i).toPerm g).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  change (∑ a, ∑ x, P.w a * (K i).w x * f a) =
    (∑ a, ∑ x, P.w (Function.update a i x) * (K i).w (a i) * f (Function.update a i x)) at eq
  unfold P at eq
  simp_rw [exchange_weight] at eq
  simp only [← sum_mul,← mul_sum,Law.total,mul_one] at eq
  simpa only [mean,mul_sum,mul_assoc] using eq

theorem eval_pr (i : I) (S : A → Prop) :
    (independent K).pr (fun a => S (a i)) = (K i).pr S := by
  rw [pr,resample K i]
  simp [pr]

theorem collision_with (i j : I) (ne : j ≠ i) (F : (I → A) → Prop)
    (other : ∀ a x, F (Function.update a i x) ↔ F a)
    {b : ℝ} (cap : ∀ a, (K i).w a ≤ b) :
    (independent K).pr (fun a => F a ∧ a i = a j) ≤ b * (independent K).pr F := by
  rw [pr,resample K i,pr,← mean_scale]
  apply mean_mono
  intro a
  simp only [other,Function.update_self,Function.update_of_ne ne,bit_and,mean_scale]
  rw [show (K i).mean (fun x => bit (x = a j)) = _ from (K i).pr_singleton (a j),mul_comm b]
  exact mul_le_mul_of_nonneg_left (cap _) (bit_nn _)

end RotaPacking.Law
