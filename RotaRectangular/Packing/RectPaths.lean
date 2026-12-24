module

public import RotaRectangular.Packing.Concentrate
public import RotaRectangular.Packing.Triangle

/-! Concentration for rectangular increments adapted to the prefix.
The drift budget is summed deterministically, then the centered matrix
is bounded via self-adjoint dilation. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound RotaPacking.Norm

namespace RotaPacking.Seq

variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
  {n T : ℕ} {V L z : ℝ}

def centered (P : Law A) (D : A → Matrix X Y ℝ) (a : A) := D a - average P D

structure Rect (P : Law A) (D : A → Matrix X Y ℝ) (μ v L : ℝ) : Prop where
  drift : controls (average P D) (μ^2)
  jump : ∀ a, controls (centered P D a) (L^2)
  right : second P D v
  left : second P (fun a => (D a)ᵀ) v

variable [Inhabited A] [DecidableEq A] [DecidableEq X] [DecidableEq Y]

def noise (K : Kernel n A) (D : Command n A (Matrix X Y ℝ)) :
    Command n A (Matrix X Y ℝ) := fun t a => centered (K t a) (D t a)

def drift (K : Kernel n A) (D : Command n A (Matrix X Y ℝ)) :
    Command n A (Matrix X Y ℝ) := fun t a _ => average (K t a) (D t a)

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X] [DecidableEq Y] in
theorem decompose (K : Kernel n A) (D : Command n A (Matrix X Y ℝ))
    (t : ℕ) (a : Path n A) :
    cum D t a = cum (drift K D) t a + cum (noise K D) t a := by
  rw [cum,cum,cum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [read,drift,noise,centered,add_sub_cancel]

theorem deviation (K : Kernel n A) (D : Command n A (Matrix X Y ℝ))
    (μ v : ℕ → ℝ) (ht : T ≤ n) (vn : 0 ≤ V) (lp : 0 < L) (zp : 0 < z)
    (bound : ∀ t < T, ∀ a, Rect (K t a) (D t a) (μ t) (v t) L)
    (sum : ∑ t ∈ range T, v t ≤ V) :
    (law K).pr (fun a => ¬ controls (cum (noise K D) T a) ((radius V L z)^2)) ≤
      ((Fintype.card X:ℝ) + Fintype.card Y) * Real.exp (-z) := by
  classical
  obtain ⟨θ,tp,small,ok⟩ := optimizer vn lp zp
  let P := law K
  let N := noise K D
  let s := radius V L z
  let bad := univ.filter (fun a => ¬ controls (cum N T a) (s^2))
  have mass : P.pr (fun a => ¬ controls (cum N T a) (s^2)) = ∑ a ∈ bad, P.w a := by
    simp [bad,Law.pr,Law.mean,bit,sum_filter]
  have tiny : θ^2 * L^2 ≤ 1/4 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) small 2).trans (by norm_num)
  rw [mass]
  refine (rect_tail take P.w P.nn P.total (cum N) (read N) v T (cum_zero N)
    (fun t _ a => cum_succ N a t) (fun _ _ _ _ eq => cum_known N eq)
    L θ tp.le tiny ?_ ?_ ?_ ?_ bad s (radius_pos lp zp) ?_).trans ?_
  · intro t lt a
    have b := (bound t lt (take t a)).jump (get a t)
    exact ⟨b,Norm.transpose b (sq_nonneg _)⟩
  · intro t lt a u w
    refine (conditional K (lt.trans_le ht) a N (fun M => u ⬝ᵥ (M *ᵥ w))).trans ?_
    rw [show (K t (take t a)).mean (fun x => u ⬝ᵥ (N t (take t a) x *ᵥ w)) = 0
      from Norm.center _ _ w u,mul_zero]
  · intro t lt a w
    refine (conditional K (lt.trans_le ht) a N (fun M => (M *ᵥ w) ⬝ᵥ (M *ᵥ w))).le.trans ?_
    have b := Norm.centered (bound t lt (take t a)).right w
    exact (mul_le_mul_of_nonneg_left b (P.weight_nn _)).trans_eq
      (by rw [mul_left_comm,← mul_assoc]; rfl)
  · intro t lt a w
    refine (conditional K (lt.trans_le ht) a N (fun M => (Mᵀ *ᵥ w) ⬝ᵥ (Mᵀ *ᵥ w))).le.trans ?_
    have b := Norm.centered_transpose (D:=D t (take t a)) (bound t lt (take t a)).left w
    exact (mul_le_mul_of_nonneg_left b (P.weight_nn _)).trans_eq
      (by rw [mul_left_comm,← mul_assoc]; rfl)
  · intro a ha
    have no := (mem_filter.mp ha).2
    unfold controls at no
    push Not at no
    obtain ⟨w,hw⟩ := no
    refine ⟨w,?_,hw.le⟩
    intro e
    subst w
    simp at hw
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by unfold s; linarith [mul_le_mul_of_nonneg_left sum (sq_nonneg θ)])) (by positivity)

theorem rectangular (K : Kernel n A) (D : Command n A (Matrix X Y ℝ))
    (μ v : ℕ → ℝ) (ht : T ≤ n) (vn : 0 ≤ V) (lp : 0 < L) (zp : 0 < z)
    (mn : ∀ t < T, 0 ≤ μ t)
    (bound : ∀ t < T, ∀ a, Rect (K t a) (D t a) (μ t) (v t) L)
    (sum : ∑ t ∈ range T, v t ≤ V) :
    (law K).pr (fun a => ¬ controls (cum D T a)
      (((∑ t ∈ range T, μ t) + radius V L z)^2)) ≤
      ((Fintype.card X:ℝ) + Fintype.card Y) * Real.exp (-z) := by
  refine le_trans ((law K).pr_mono ?_) (deviation K D μ v ht vn lp zp bound sum)
  intro a bad good
  apply bad
  rw [decompose K]
  have nm (i : ℕ) (hi : i ∈ range T) := mn i (mem_range.mp hi)
  refine triangle (sum_nonneg nm) (radius_pos lp zp).le ?_ good
  exact series (range T) (fun t => read (drift K D) t a) μ nm
    (fun i hi => (bound i (mem_range.mp hi) (take i a)).drift)

end RotaPacking.Seq
