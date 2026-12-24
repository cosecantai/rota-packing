module

public import RotaRectangular.Packing.LocalDraw

/-! One-step disintegration. The weight for a local value includes passage
of the current tests, hence it is only a subprobability. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Replay

variable {A B : Type*} [Fintype A] [Fintype B] {P : Law B} {Q : Law A}
  {π : B → A} {G : B → Prop} {δ : ℝ}

def slice (π : B → A) (G : B → Prop) (x : A) (y : B) := G y ∧ π y = x

def ratio (P : Law B) (Q : Law A) (π : B → A) (G : B → Prop) (x : A) :=
  if Q.w x = 0 then 1 else P.pr (slice π G x) / Q.w x

def rest (P : Law B) (π : B → A) (G : B → Prop) (x : A) := P.cond (slice π G x)

theorem ratio_nn (P : Law B) (Q : Law A) (π : B → A) (G : B → Prop) (x : A) :
    0 ≤ ratio P Q π G x := by
  unfold ratio
  split
  · norm_num
  · exact div_nonneg (P.pr_nn _) (Q.nn _)

theorem ratio_mean (P : Law B) (Q : Law A) (π : B → A) (G : B → Prop) :
    Q.mean (ratio P Q π G) ≤ 1 := by
  classical
  have total : (∑ x, P.pr (slice π G x)) = P.pr G := by
    simp only [Law.pr,Law.mean,slice,bit_and,← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    simp [bit]
  refine le_trans ?_ (total.trans_le (P.pr_le_one G))
  apply sum_le_sum
  intro x _
  unfold ratio
  split
  · rename_i h; rw [h,zero_mul]; exact P.pr_nn _
  · rename_i h; exact le_of_eq (mul_div_cancel₀ _ h)

theorem ratio_close (d : 0 ≤ δ)
    (test : ∀ x, Q.w x ≠ 0 → |P.pr (slice π G x) - Q.w x| ≤ δ * Q.w x)
    (x : A) : |ratio P Q π G x - 1| ≤ δ := by
  unfold ratio
  split
  · simpa using d
  · rename_i h
    have pos := lt_of_le_of_ne (Q.nn _) (Ne.symm h)
    rw [div_sub_one h,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact test x h

theorem factor (P : Law B) (Q : Law A) (π : B → A) {G : B → Prop}
    {y : B} (pass : G y) (seen : Q.w (π y) ≠ 0) :
    P.w y = Q.w (π y) * (rest P π G (π y)).w y * ratio P Q π G (π y) := by
  have e := P.cond_mul (slice π G (π y)) y
  rw [bit_yes (show slice π G (π y) y from ⟨pass,rfl⟩),mul_one] at e
  simp only [rest,ratio,seen,↓reduceIte]
  rw [← e]
  field_simp

omit [Fintype A] in
theorem inherited {x : A} (ok : 0 < P.pr (slice π G x)) {y : B}
    (hit : (rest P π G x).w y ≠ 0) : G y ∧ π y = x ∧ P.w y ≠ 0 := by
  obtain ⟨⟨a,b⟩,c⟩ := P.cond_support ok hit
  exact ⟨a,b,c⟩

end RotaPacking.Replay

namespace RotaPacking.LocalDraw

variable {I Y B : Type*} [DecidableEq I] [Fintype I] [Fintype Y] [Fintype B]
  {L : I → Finset Y} {b δ : ℝ} {P : Law B} {π : B → I → Y} {G : B → Prop}

theorem ratio_bound (u : ∀ i, (L i).Nonempty) (bn : 0 ≤ b)
    (bound : ∀ i, ((L i).card:ℝ)⁻¹ ≤ b) (cheap : Law.collisionCost I b ≤ 1/2)
    (dn : 0 ≤ δ)
    (test : ∀ f, feasible L f → |P.pr (Replay.slice π G f) - nominal L| ≤ δ * nominal L)
    (x : I → Y) :
    |Replay.ratio P (tuple u) π G x - 1| ≤ δ + Law.collisionCost I b := by
  have cn : 0 ≤ Law.collisionCost I b := by unfold Law.collisionCost; positivity
  apply Replay.ratio_close (by positivity)
  intro f hit
  have ok := support bn bound cheap hit
  have size := feasible_mass u ok
  have up := tuple_mass_lower u ok
  have lo := mul_le_mul_of_nonneg_right (lower u bn bound) ((tuple u).nn f)
  rw [size] at lo
  have h := abs_le.mp (test f ok)
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,mul_le_mul_of_nonneg_left up dn,
    mul_nonneg cn ((tuple u).nn f)]

end RotaPacking.LocalDraw
