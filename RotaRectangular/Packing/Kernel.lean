module

public import RotaRectangular.Packing.Law

/-! Operations on finite probability laws for replay, conditioning and
independent choices at the different holes of a row. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Law

variable {Ω A I : Type*} [Fintype Ω] [Fintype A] [Fintype I] (P : Law Ω)

theorem mean_congr {f g : Ω → ℝ} (h : ∀ a, P.w a ≠ 0 → f a = g a) :
    P.mean f = P.mean g := by
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : P.w a = 0
  · simp [ha]
  · rw [h a ha]

theorem mean_le {f g : Ω → ℝ} (h : ∀ a, P.w a ≠ 0 → f a ≤ g a) :
    P.mean f ≤ P.mean g := by
  refine sum_le_sum fun a _ => ?_
  by_cases ha : P.w a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h a ha) (P.nn a)

theorem pr_eq (A : Ω → Prop) (B : Ω → Prop) (h : ∀ a, P.w a ≠ 0 → (A a ↔ B a)) :
    P.pr A = P.pr B :=
  P.mean_congr (fun a ha => congrArg bit (propext (h a ha)))

theorem pr_singleton (a : Ω) : P.pr (fun b => b = a) = P.w a := by
  classical
  simp [pr,mean,bit]

def point (x : Ω) : Law Ω where
  w a := bit (a = x)
  nn _ := bit_nn _
  total := by classical simp [bit]

@[simp] theorem mean_point (x : Ω) (f : Ω → ℝ) : (point x).mean f = f x := by
  classical
  simp [mean,point,bit]

def bind (K : Ω → Law A) : Law A where
  w a := P.mean (fun b => (K b).w a)
  nn _ := P.mean_nn (fun _ => Law.nn _ _)
  total := by
    rw [← P.mean_sum univ (fun a b => (K b).w a)]
    simp [Law.total]

theorem mean_bind (K : Ω → Law A) (f : A → ℝ) :
    (P.bind K).mean f = P.mean (fun a => (K a).mean f) := by
  simp only [mean,bind,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem pr_bind (K : Ω → Law A) (A' : A → Prop) :
    (P.bind K).pr A' = P.mean (fun a => (K a).pr A') := P.mean_bind K _

def map (g : Ω → A) := P.bind (fun a => point (g a))

theorem mean_map (g : Ω → A) (f : A → ℝ) :
    (P.map g).mean f = P.mean (fun a => f (g a)) := by simp [map,mean_bind]

theorem pr_map (g : Ω → A) (A' : A → Prop) :
    (P.map g).pr A' = P.pr (fun a => A' (g a)) := P.mean_map g _

theorem mass_map (g : Ω → A) (a : A) :
    (P.map g).w a = P.pr (fun b => g b = a) := by rw [← pr_singleton,pr_map]

def joint (K : Ω → Law A) : Law (Ω × A) where
  w a := P.w a.1 * (K a.1).w a.2
  nn _ := mul_nonneg (P.nn _) (Law.nn _ _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,Law.total]

theorem mean_joint (K : Ω → Law A) (f : Ω × A → ℝ) :
    (P.joint K).mean f = P.mean (fun a => (K a).mean (fun b => f (a,b))) := by
  simp [mean,joint,Fintype.sum_prod_type,mul_sum,mul_assoc]

def cond (B : Ω → Prop) : Law Ω :=
  if h : 0 < P.pr B then
    { w := fun a => P.w a * bit (B a) / P.pr B
      nn := fun a => div_nonneg (mul_nonneg (P.nn a) (bit_nn _)) h.le
      total := by simp_rw [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ h.ne' }
  else P

theorem cond_mul (B : Ω → Prop) (a : Ω) :
    P.pr B * (P.cond B).w a = P.w a * bit (B a) := by
  unfold cond
  split
  · rename_i h
    exact mul_div_cancel₀ _ h.ne'
  · rename_i h
    have eq := le_antisymm (le_of_not_gt h) (P.pr_nn B)
    rw [eq,zero_mul]
    exact le_antisymm (mul_nonneg (P.nn _) (bit_nn _))
      ((single_le_sum (f := fun b => P.w b * bit (B b))
        (fun b _ => mul_nonneg (P.nn _) (bit_nn _)) (mem_univ a)).trans_eq eq)

theorem cond_mean (B : Ω → Prop) (f : Ω → ℝ) :
    P.pr B * (P.cond B).mean f = P.mean (fun a => bit (B a) * f a) := by
  simp [mean,mul_sum,← mul_assoc,cond_mul]

theorem cond_pr (B C : Ω → Prop) :
    P.pr B * (P.cond B).pr C = P.pr (fun a => B a ∧ C a) := by
  simpa only [pr,bit_and] using P.cond_mean B (fun a => bit (C a))

theorem cond_support {B : Ω → Prop} (pos : 0 < P.pr B) {a : Ω}
    (hit : (P.cond B).w a ≠ 0) : B a ∧ P.w a ≠ 0 := by
  have h := mul_ne_zero pos.ne' hit
  rw [cond_mul] at h
  exact ⟨by by_contra hn; simp [hn] at h,left_ne_zero_of_mul h⟩

variable [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]

def independent (K : ∀ i, Law (X i)) : Law (∀ i, X i) where
  w a := ∏ i, (K i).w (a i)
  nn _ := prod_nonneg fun _ _ => Law.nn _ _
  total := by
    rw [← Fintype.prod_sum (fun i => (K i).w)]
    simp [Law.total]

theorem mean_independent (K : ∀ i, Law (X i)) (f : ∀ i, X i → ℝ) :
    (independent K).mean (fun a => ∏ i, f i (a i)) = ∏ i, (K i).mean (f i) := by
  unfold mean independent
  simp only [← prod_mul_distrib]
  rw [Fintype.prod_sum (fun i x => (K i).w x * f i x)]

theorem pr_independent (K : ∀ i, Law (X i)) (S : Finset I) (A : ∀ i, X i → Prop) :
    (independent K).pr (fun a => ∀ i ∈ S, A i (a i)) =
      ∏ i ∈ S, (K i).pr (A i) := by
  let f (i : I) (x : X i) := if i ∈ S then bit (A i x) else 1
  have eq (a : ∀ i, X i) : bit (∀ i ∈ S, A i (a i)) = ∏ i, f i (a i) := by
    by_cases h : ∀ i ∈ S, A i (a i)
    · rw [bit_yes h]
      exact (prod_eq_one (fun i _ => by by_cases hi : i ∈ S <;> simp [f,hi,h])).symm
    · rw [bit_no h]
      push Not at h
      obtain ⟨i,hi,hn⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [f,hi,hn])).symm
  simp_rw [pr,eq,mean_independent K f]
  have step (i : I) : (K i).mean (f i) =
      if i ∈ S then (K i).pr (A i) else 1 := by
    by_cases h : i ∈ S <;> simp [f,h,pr]
  simp_rw [step]
  rw [prod_ite_mem,univ_inter]
  rfl

end RotaPacking.Law
