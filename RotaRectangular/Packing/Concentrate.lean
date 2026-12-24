module

public import RotaRectangular.Packing.Sequence
public import RotaRectangular.Packing.Variance

/-! Concentration at a fixed endpoint for finite-path processes. The
drift and variance budgets can depend on that endpoint. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound RotaPacking.Norm

namespace RotaPacking.Seq

variable {A B : Type*} [Inhabited A] {n t T : ℕ} {a b : Path n A}
  {V L z : ℝ}

abbrev Command (n : ℕ) (A B : Type*) := ℕ → Path n A → A → B

def read (D : Command n A B) (t : ℕ) (a : Path n A) := D t (take t a) (get a t)

def cum [AddCommMonoid B] (D : Command n A B) (t : ℕ) (a : Path n A) :=
  ∑ s ∈ range t, read D s a

@[simp] theorem cum_zero [AddCommMonoid B] (D : Command n A B) (a : Path n A) :
    cum D 0 a = 0 := by simp [cum]

theorem cum_succ [AddCommMonoid B] (D : Command n A B) (a : Path n A) (t : ℕ) :
    cum D (t+1) a = cum D t a + read D t a := sum_range_succ ..

theorem cum_known [AddCommMonoid B] (D : Command n A B) (h : take t a = take t b) :
    cum D t a = cum D t b := by
  refine sum_congr rfl fun s hs => ?_
  have lt := mem_range.mp hs
  rw [read,read,take_mono lt.le h,take_iff.mp h s lt]

def radius (V L z : ℝ) := 8 * (Real.sqrt (V*z) + L*z)

theorem radius_pos (lp : 0 < L) (zp : 0 < z) : 0 < radius V L z := by
  unfold radius; positivity

theorem optimizer (vn : 0 ≤ V) (lp : 0 < L) (zp : 0 < z) :
    ∃ θ : ℝ, 0 < θ ∧ θ*L ≤ 1/2 ∧ 4*(θ^2*V) - θ*radius V L z ≤ -z := by
  let s := Real.sqrt (V*z) + L*z
  have sp : 0 < s := by unfold s; positivity
  let θ := z/(4*s)
  have tp : 0 < θ := by unfold θ; positivity
  have eq : θ*(4*s) = z := div_mul_cancel₀ _ (by positivity)
  have es : θ*s = z/4 := by linarith
  have ll : L*z ≤ s := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have vv : V*z ≤ s^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ V*z by positivity)]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨θ,tp,?_,?_⟩
  · apply le_of_mul_le_mul_right _ zp
    linarith [mul_le_mul_of_nonneg_left ll tp.le]
  · have sq : θ^2 * (V*z) ≤ (z/4)^2 :=
      (mul_le_mul_of_nonneg_left vv (sq_nonneg θ)).trans_eq (by rw [← mul_pow,es])
    have v : 4*(θ^2*V) ≤ z := by
      apply le_of_mul_le_mul_right _ zp
      linarith [sq_nonneg z]
    change 4*(θ^2*V) - θ*(8*s) ≤ -z
    linarith

variable [Fintype A] [DecidableEq A] {K : Kernel n A}

theorem conditional (K : Kernel n A) (ht : t < n) (a : Path n A)
    (D : Command n A B) (f : B → ℝ) :
    (law K).localMean (fiber (take t) a) (fun b => f (read D t b)) =
      (law K).weight (fiber (take t) a) * (K t (take t a)).mean (fun x => f (D t (take t a) x)) := by
  rw [← local_mean K ht a]
  refine sum_congr rfl fun b hb => ?_
  simp only [read,(mem_filter.mp hb).2]

def Scalar (P : Law A) (D : A → ℝ) (μ v L : ℝ) :=
  ∀ θ : ℝ, |θ| * L ≤ 1 →
    P.mean (fun a => Real.exp (θ * D a)) ≤ Real.exp (|θ| * μ + θ^2*v)

theorem scalar_side (K : Kernel n A) (D : Command n A ℝ) (μ v : ℕ → ℝ)
    (ht : T ≤ n)
    (bound : ∀ t < T, ∀ a, Scalar (K t a) (D t a) (μ t) (v t) L)
    {θ : ℝ} (small : |θ| * L ≤ 1) (s : ℝ) :
    (law K).pr (fun a => s ≤ θ * cum D T a) ≤
      Real.exp (|θ| * (∑ t ∈ range T, μ t) + θ^2*(∑ t ∈ range T, v t) - s) := by
  let c t := |θ| * μ t + θ^2*v t
  have step (t : ℕ) (lt : t < T) (a) :
      (law K).localMean (fiber (take t) a)
        (fun b => Real.exp (θ*cum D (t+1) b - θ*cum D t b)) ≤
        Real.exp (c t) * (law K).weight (fiber (take t) a) := by
    simp only [cum_succ,mul_add,add_sub_cancel_left]
    rw [conditional K (lt.trans_le ht) a D (fun x => Real.exp (θ*x)),mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (bound _ lt _ θ small) ((law K).weight_nn _)
  have exp := (law K).exponential take (fun t a => θ*cum D t a) c T (by simp)
    (fun _ _ _ _ eq => by rw [cum_known D eq]) step
  simp only [c,sum_add_distrib,← mul_sum] at exp
  rw [sub_eq_add_neg,Real.exp_add]
  exact ((law K).exp_markov (fun _ h => h)).trans
    (mul_le_mul_of_nonneg_right exp (Real.exp_pos _).le)

theorem scalar (K : Kernel n A) (D : Command n A ℝ) (μ v : ℕ → ℝ)
    (ht : T ≤ n) (vn : 0 ≤ V) (lp : 0 < L) (zp : 0 < z)
    (bound : ∀ t < T, ∀ a, Scalar (K t a) (D t a) (μ t) (v t) L)
    (sum : ∑ t ∈ range T, v t ≤ V) :
    (law K).pr (fun a => (∑ t ∈ range T, μ t) + radius V L z ≤ |cum D T a|) ≤
      2 * Real.exp (-z) := by
  obtain ⟨θ,tp,small,ok⟩ := optimizer vn lp zp
  let M := ∑ t ∈ range T, μ t
  let s := θ * (M + radius V L z)
  have side (u : ℝ) (eq : |u| = θ) :
      (law K).pr (fun a => s ≤ u * cum D T a) ≤ Real.exp (-z) := by
    refine (scalar_side K D μ v ht bound (θ:=u) (by rw [eq]; linarith) s).trans ?_
    rw [Real.exp_le_exp,← sq_abs,eq]
    unfold s M
    linarith [mul_le_mul_of_nonneg_left sum (sq_nonneg θ),mul_nonneg (sq_nonneg θ) vn]
  have both := add_le_add (side θ (abs_of_pos tp)) (side (-θ) (by simp [abs_of_pos tp]))
  rw [two_mul]
  refine le_trans ((law K).union_two ?_) both
  intro a hit
  rcases le_abs.mp hit with ge|le
  · exact Or.inl (mul_le_mul_of_nonneg_left ge tp.le)
  · exact Or.inr (by rw [neg_mul,← mul_neg]; exact mul_le_mul_of_nonneg_left le tp.le)

end RotaPacking.Seq
