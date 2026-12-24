module

public import RotaRectangular.Packing.ReplayBound

/-! A comparison for all events automatically compares any subsequent
random kernel shared by the two experiments. The additive error is paid
once, by testing the set of positive excess of the two base measures. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking

namespace Law

variable {Ω A : Type*} [Fintype Ω] [Fintype A]
  {P Q : Law Ω} {E : Ω → Prop} {δ : ℝ}

theorem compare_post (h : ∀ F : Ω → Prop, (∀ x, F x → E x) → P.pr F ≤ 2*Q.pr F + δ)
    (K : Ω → Law A) (B : Ω × A → Prop) (on : ∀ x y, B (x,y) → E x) :
    (P.joint K).pr B ≤ 2*(Q.joint K).pr B + δ := by
  let F (x : Ω) := E x ∧ 2*Q.w x < P.w x
  let f (x : Ω) := (K x).pr (fun y => B (x,y))
  have point (x) : P.w x*f x - 2*(Q.w x*f x) ≤
      P.w x * bit (F x) - 2*(Q.w x * bit (F x)) := by
    have nn : 0 ≤ f x := (K x).pr_nn _
    have hi : f x ≤ 1 := (K x).pr_le_one _
    by_cases yes : F x
    · rw [bit_yes yes]
      linarith [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr yes.2.le)]
    · rw [bit_no yes]
      by_cases ok : E x
      · have le := le_of_not_gt (fun g => yes ⟨ok,g⟩)
        linarith [mul_le_mul_of_nonneg_right le nn]
      · have no (y) : ¬ B (x,y) := fun b => ok (on x y b)
        simp [f,pr,no]
  have total := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at total
  rw [pr,pr,mean_joint,mean_joint]
  change P.mean f ≤ 2*Q.mean f + δ
  have e := h F (fun _ g => g.1)
  unfold pr mean at e
  unfold mean
  linarith

end Law

namespace Replay

variable {A B X : Type*} [Inhabited A] [Inhabited B] [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] {n : ℕ} {δ : ℕ → ℝ} {θ : ℝ}
  {P : Kernel n B} {Q : Kernel n A} {R : Rest n A B} {r : Factor n A B}

theorem compare_post (near : Close Q r δ) (big : 12 ≤ θ)
    (small : ∀ t < n, θ * δ t ≤ 1)
    (budget : θ^2 * (∑ t ∈ range n, (δ t)^2) ≤ θ / 20)
    (K : Path n B → Law X) (E : Path n B × X → Prop)
    (F : Pair n A B × X → Prop) (project : Path n B → Path n A)
    (h : ∀ b x, (law P).w b ≠ 0 → E (b,x) →
      Agrees P Q R r (project b) b ∧ F ((project b,b),x)) :
    ((law P).joint K).pr E ≤
      2 * ((joint Q R).joint (fun a => K a.2)).pr F + Real.exp (-θ / 2) := by
  let lift (b : Path n B) := (project b,b)
  let V := (law P).map lift
  let J (a : Pair n A B) := K a.2
  let C (a : Pair n A B × X) := F a ∧ E (a.1.2,a.2)
  let U (a : Pair n A B) := ∃ x, E (a.2,x)
  have cmp (Y : Pair n A B → Prop) (good : ∀ a, Y a → U a) :
      V.pr Y ≤ 2*(joint Q R).pr Y + Real.exp (-θ/2) := by
    rw [show V = (law P).map lift from rfl,Law.pr_map]
    refine compare near big small budget _ _ project ?_
    intro b hb hit
    obtain ⟨x,hx⟩ := good (lift b) hit
    exact ⟨(h b x hb hx).1,hit⟩
  have result := Law.compare_post cmp J C (fun _ y hit => ⟨y,hit.2⟩)
  refine le_trans ?_ (result.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (Law.pr_mono _ (fun _ e => e.1)) (by norm_num)) _))
  rw [Law.pr,Law.pr,Law.mean_joint,Law.mean_joint]
  unfold V
  rw [Law.mean_map]
  apply Law.mean_le
  intro b hb
  exact (K b).mean_mono fun x => bit_mono fun hx => ⟨(h b x hb hx).2,hx⟩

end Replay
end RotaPacking
