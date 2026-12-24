module

public import RotaRectangular.Packing.Slices
public import RotaRectangular.Packing.PathWeights
public import RotaRectangular.Packing.Comparison

/-! The whole local trajectory may be generated before conditional
replay. The shared-prefix calculation proves this directly from the
sequential transition weights. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaRectangular.TraceBound

namespace RotaPacking.Replay

abbrev Rest (n : ℕ) (A B : Type*) [Fintype B] :=
  ℕ → Path n A → Path n B → A → Law B

abbrev Pair (n : ℕ) (A B : Type*) := Path n A × Path n B

abbrev Factor (n : ℕ) (A B : Type*) := ℕ → Path n A → Path n B → A → ℝ

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Inhabited A] [Inhabited B] {n t : ℕ}
  {Q : Kernel n A} {R : Rest n A B} {r : Factor n A B} {δ : ℕ → ℝ}

def replay (R : Rest n A B) (a : Path n A) : Kernel n B :=
  fun t b => R t (take t a) b (get a t)

def joint (Q : Kernel n A) (R : Rest n A B) : Law (Pair n A B) :=
  (law Q).joint fun a => law (replay R a)

def history (t : ℕ) (p : Pair n A B) : Pair n A B := (take t p.1,take t p.2)

def increment (r : Factor n A B) (t : ℕ) (p : Pair n A B) :=
  r t (take t p.1) (take t p.2) (get p.1 t)

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem causal (R : Rest n A B) {a a' : Path n A}
    (eq : take t a = take t a') (b : Path n B) :
    prob (replay R a) t b = prob (replay R a') t b := by
  apply prod_congr rfl
  intro i hi
  have e := mem_range.mp hi
  simp only [replay,take_mono e.le eq,take_iff.mp eq i e]

theorem past_set (t : ℕ) (a : Path n A) (b : Path n B) :
    fiber (history t) (a,b) = fiber (take t) a ×ˢ fiber (take t) b := by
  ext ⟨x,y⟩
  simp [fiber,history]

theorem local_eq (Q : Kernel n A) (R : Rest n A B) (ht : t < n)
    (a : Path n A) (b : Path n B) (r : Factor n A B) :
    (joint Q R).localMean (fiber (history t) (a,b)) (increment r t) =
      prob (replay R a) t b *
        ((law Q).weight (fiber (take t) a) * (Q t (take t a)).mean (r t (take t a) (take t b))) := by
  rw [← local_mean Q ht a,past_set,Law.localMean,Law.localMean,mul_sum,sum_product]
  refine sum_congr rfl fun x hx => ?_
  have eq := (mem_filter.mp hx).2
  have weight := prefix_mass (replay R x) ht.le b
  rw [causal R eq] at weight
  rw [← weight,Law.weight,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  change (law Q).w x * (law (replay R x)).w y *
    r t (take t x) (take t y) (get x t) = _
  rw [eq,(mem_filter.mp hy).2]
  ring

theorem weight_eq (Q : Kernel n A) (R : Rest n A B) (ht : t < n)
    (a : Path n A) (b : Path n B) :
    (joint Q R).weight (fiber (history t) (a,b)) =
      prob (replay R a) t b * (law Q).weight (fiber (take t) a) := by
  have eq := local_eq Q R ht a b (fun _ _ _ _ => 1)
  unfold increment at eq
  simpa only [Law.mean_const,Law.local_const,one_mul,mul_one] using eq

theorem likelihood (Q : Kernel n A) (R : Rest n A B)
    (nn : ∀ i < n, ∀ a b x, 0 ≤ r i a b x)
    (mean : ∀ i < n, ∀ a b, (Q i a).mean (r i a b) ≤ 1)
    (close : ∀ i < n, ∀ a b x, |r i a b x - 1| ≤ δ i) :
    Likelihood (joint Q R) history (increment r) δ n := by
  refine ⟨?_,fun i hi p => nn i hi _ _ _,?_,fun i hi p => close i hi _ _ _⟩
  · rintro i _ ⟨a,b⟩ ⟨u,v⟩ e j hj
    obtain ⟨l,h⟩ := Prod.mk.inj e
    change r j (take j a) (take j b) (get a j) = r j (take j u) (take j v) (get u j)
    rw [take_mono hj.le l,take_mono hj.le h,take_iff.mp l j hj]
  · rintro i hi ⟨a,b⟩
    rw [local_eq Q R hi,weight_eq Q R hi]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Law.weight_nn _ _) (mean _ hi _ _))
      (prob_nn ..)

end RotaPacking.Replay
