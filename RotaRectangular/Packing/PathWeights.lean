module

public import RotaRectangular.Packing.Kernel
public import RotaRectangular.Packing.Sequence

/-! Prefix and branching probabilities under a mixture of path kernels. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular.TraceBound

namespace RotaPacking

namespace Law

variable {Ω A : Type*} [Fintype Ω] [Fintype A] (P : Law Ω)

theorem weight_bind (K : Ω → Law A) (S : Finset A) :
    (P.bind K).weight S = P.mean (fun a => (K a).weight S) := by
  unfold weight
  exact (P.mean_sum S (fun b a => (K a).w b)).symm

theorem local_bind (K : Ω → Law A) (S : Finset A) (f : A → ℝ) :
    (P.bind K).localMean S f = P.mean (fun a => (K a).localMean S f) := by
  simp only [localMean,bind,mean,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem weight_eq_pr (S : Finset Ω) : P.weight S = P.pr (· ∈ S) := by
  classical
  simp [weight,pr,mean,bit]

theorem localPr_eq_pr (S : Finset Ω) (A : Ω → Prop) :
    P.localPr S A = P.pr (fun a => a ∈ S ∧ A a) := by
  classical
  unfold localPr localMean pr mean
  rw [← sum_filter_of_ne (s := univ) (p := fun a => a ∈ S)]
  · simp
    exact sum_congr rfl fun a ha => by simp [ha]
  · intro a _ ha
    by_contra out
    simp [out] at ha

end Law

namespace Seq

variable {A : Type*} [Inhabited A] [DecidableEq A] [Fintype A]
  {n t : ℕ} {a : Path n A}

theorem branch_weight (P : Law (Path n A)) (ht : t < n) (a : Path n A) (x : A) :
    P.localPr (fiber (take t) a) (fun b => get b t = x) =
      P.weight (fiber (take (t+1)) (put a t x)) := by
  rw [P.localPr_eq_pr,P.weight_eq_pr]
  apply P.pr_eq
  intro b _
  simp only [fiber,mem_filter,mem_univ,true_and,take_next ht]

theorem path_step (K : Kernel n A) (ht : t < n) (a : Path n A) (x : A) :
    (law K).weight (fiber (take (t+1)) (put a t x)) =
      (law K).weight (fiber (take t) a) * (K t (take t a)).w x := by
  rw [prefix_mass _ ht,prefix_mass _ ht.le,prob_put _ _ ht]

omit [DecidableEq A] [Fintype A] in
theorem get_path (a : Path n A) (ht : t < n) :
    take (t+1) (put a t (get a t)) = take (t+1) a := by
  exact ((take_next ht (get a t)).mpr ⟨rfl,rfl⟩).symm

theorem past_hit (K : Kernel n A) (ha : (law K).w a ≠ 0) (ht : t < n) :
    (K t (take t a)).w (get a t) ≠ 0 := by
  change prob K n a ≠ 0 at ha
  exact fun h => ha (prod_eq_zero (mem_range.mpr ht) h)

end Seq
end RotaPacking
