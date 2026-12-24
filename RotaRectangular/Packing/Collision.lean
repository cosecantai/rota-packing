module

public import RotaRectangular.Packing.Resample

/-! A collision costs O(k² / b), including after asking for one
coordinate to land in a specified set. This yields a second-order
error in the probability of avoiding all specified sets. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Law

variable {I A Ω : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype Ω]
  {K : I → Law A} {b : ℝ}

theorem pr_split (P : Law Ω) (F G : Ω → Prop) :
    P.pr F = P.pr (fun a => G a ∧ F a) + P.pr (fun a => ¬ G a ∧ F a) := by
  rw [pr,pr,pr,← mean_add]
  apply congrArg
  funext a
  by_cases h : G a <;> simp [h]

theorem pr_compl (P : Law Ω) (A : Ω → Prop) :
    P.pr (fun a => ¬ A a) = 1 - P.pr A := by
  have h := P.pr_split (fun _ => True) A
  simp [pr] at h ⊢
  linarith

theorem pr_not_and (P : Law Ω) (F G : Ω → Prop) :
    P.pr (fun a => F a ∧ G a) ≤
      P.pr F * P.pr G + P.pr (fun a => ¬ F a ∧ ¬ G a) := by
  have a := P.pr_split G F
  have b := P.pr_split (fun a => ¬ F a) G
  have c := P.pr_compl F
  have le := mul_nonneg (sub_nonneg.mpr (P.pr_le_one F)) (sub_nonneg.mpr (P.pr_le_one G))
  have comm : P.pr (fun a => G a ∧ ¬ F a) = P.pr (fun a => ¬ F a ∧ G a) :=
    P.pr_eq _ _ (fun _ _ => and_comm)
  have comm' : P.pr (fun a => ¬ G a ∧ ¬ F a) = P.pr (fun a => ¬ F a ∧ ¬ G a) :=
    P.pr_eq _ _ (fun _ _ => and_comm)
  linarith

def collisionCost (I : Type*) [Fintype I] (b : ℝ) := (Fintype.card I:ℝ)^2 * b

theorem collision_guard (cap : ∀ i a, (K i).w a ≤ b) (bn : 0 ≤ b)
    (F : (I → A) → Prop)
    (free : ∀ i j : I, i ≠ j →
      (∀ a x, F (Function.update a i x) ↔ F a) ∨
      (∀ a x, F (Function.update a j x) ↔ F a)) :
    (independent K).pr (fun a => F a ∧ ¬ Function.Injective a) ≤
      collisionCost I b * (independent K).pr F := by
  let Q := independent K
  let E (p : I × I) (a : I → A) := F a ∧ p.1 ≠ p.2 ∧ a p.1 = a p.2
  have each (p : I × I) (_ : p ∈ univ) : Q.pr (E p) ≤ b * Q.pr F := by
    obtain ⟨i,j⟩ := p
    by_cases ne : i = j
    · have no (a) : ¬ E (i,j) a := fun h => h.2.1 ne
      simp only [pr,bit_no (no _),mean_const]
      exact mul_nonneg bn (Q.pr_nn _)
    · rcases free i j ne with fi | fj
      · exact (Q.pr_mono (fun a h => ⟨h.1,h.2.2⟩)).trans
          (collision_with K i j (Ne.symm ne) F fi (cap i))
      · exact (Q.pr_mono (fun a h => ⟨h.1,h.2.2.symm⟩)).trans
          (collision_with K j i ne F fj (cap j))
  refine (Q.union_bound univ E ?_).trans ((sum_le_sum each).trans_eq ?_)
  · rintro a ⟨h,no⟩
    unfold Function.Injective at no
    push Not at no
    obtain ⟨i,j,e,ne⟩ := no
    exact ⟨(i,j),mem_univ _,h,ne,e⟩
  · simp [Q,collisionCost,pow_two,mul_assoc]

theorem distinct_lower (cap : ∀ i a, (K i).w a ≤ b) (bn : 0 ≤ b) :
    1 - collisionCost I b ≤ (independent K).pr Function.Injective := by
  have pair := collision_guard cap bn (fun _ => True) (fun _ _ _ => Or.inl (fun _ _ => Iff.rfl))
  have one : (independent K).pr (fun _ => True) = 1 := by simp [pr]
  simp only [true_and,one,mul_one] at pair
  rw [pr_compl] at pair
  linarith

theorem collision_any (cap : ∀ i a, (K i).w a ≤ b) (bn : 0 ≤ b)
    (F : I → A → Prop) :
    (independent K).pr (fun a => ¬ Function.Injective a ∧ ¬ ∀ i, ¬ F i (a i)) ≤
      collisionCost I b * ∑ i, (K i).pr (F i) := by
  let E (i : I) (a : I → A) := F i (a i) ∧ ¬ Function.Injective a
  have each (i : I) (_ : i ∈ univ) :
      (independent K).pr (E i) ≤ collisionCost I b * (K i).pr (F i) := by
    rw [← eval_pr K i]
    apply collision_guard cap bn
    intro j k ne
    by_cases e : i = j
    · right; intro a x; simp [e,ne]
    · left; intro a x; simp [e]
  rw [mul_sum]
  refine ((independent K).union_bound univ E ?_).trans (sum_le_sum each)
  rintro a ⟨ne,h⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,mem_univ _,hi,ne⟩

theorem distinct_avoid (cap : ∀ i a, (K i).w a ≤ b) (bn : 0 ≤ b)
    (cheap : collisionCost I b ≤ 1/2) (F : I → A → Prop) :
    ((independent K).cond Function.Injective).pr (fun a => ∀ i, ¬ F i (a i)) ≤
      (∏ i, (1 - (K i).pr (F i))) + 2 * collisionCost I b * ∑ i, (K i).pr (F i) := by
  let Q := independent K
  let good (a : I → A) := ∀ i, ¬ F i (a i)
  have low : 1/2 ≤ Q.pr Function.Injective :=
    (show 1/2 ≤ 1 - collisionCost I b by linarith).trans (distinct_lower cap bn)
  have clean : Q.pr good = ∏ i, (1 - (K i).pr (F i)) := by
    simpa [Q,good,pr_compl] using pr_independent K univ (fun i x => ¬ F i x)
  have hit := (Q.pr_not_and Function.Injective good).trans
    (add_le_add le_rfl (collision_any cap bn F))
  rw [clean] at hit
  apply le_of_mul_le_mul_left _ (show 0 < Q.pr Function.Injective by linarith)
  rw [cond_pr,mul_add]
  refine hit.trans (add_le_add le_rfl ?_)
  have nn : 0 ≤ collisionCost I b := by unfold collisionCost; positivity
  have nsum := sum_nonneg (s:=univ) (fun i _ => (K i).pr_nn (F i))
  linarith [mul_le_mul_of_nonneg_right low (mul_nonneg nn nsum)]

end RotaPacking.Law
