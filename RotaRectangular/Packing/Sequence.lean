module

public import RotaRectangular.Packing.Process

/-! Sequential sampling on a finite time interval. Each transition sees
the prefix before that step. The prefix formula identifies the conditional
law by direct finite summation, including off-support histories. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular.TraceBound

namespace RotaPacking.Seq

variable {A : Type*} [Inhabited A] {n t s : ℕ} {a b : Fin n → A}

abbrev Path (n : ℕ) (A : Type*) := Fin n → A

def get (a : Path n A) (t : ℕ) : A := if h : t < n then a ⟨t,h⟩ else default

def put (a : Path n A) (t : ℕ) (x : A) : Path n A :=
  if h : t < n then Function.update a ⟨t,h⟩ x else a

def take (t : ℕ) (a : Path n A) : Path n A :=
  fun i => if i.val < t then a i else default

@[simp] theorem take_zero (a : Path n A) : take 0 a = default := by
  funext i
  simp [take]

@[simp] theorem take_full (a : Path n A) : take n a = a := by
  funext i
  simp [take]

theorem get_take (a : Path n A) (t s : ℕ) :
    get (take t a) s = if s < t then get a s else default := by
  unfold get take
  split_ifs <;> rfl

theorem get_put (a : Path n A) (x : A) (ht : t < n) (s : ℕ) :
    get (put a t x) s = if s = t then x else get a s := by
  simp only [put,get,dite_eq_left ht]
  by_cases hs : s < n
  · simp only [dite_eq_left hs]
    by_cases he : s = t
    · subst s; simp
    · have ne : (⟨s,hs⟩ : Fin n) ≠ ⟨t,ht⟩ := by simpa using he
      simp [he,ne]
  · have he : s ≠ t := by omega
    simp [hs,he]

theorem take_iff : take t a = take t b ↔ ∀ i < t, get a i = get b i := by
  constructor
  · intro eq i hi
    simpa [get_take,hi] using congrArg (fun v => get v i) eq
  · intro h
    funext i
    by_cases hi : i.val < t
    · simpa [take,get,hi] using h i.val hi
    · simp [take,hi]

theorem take_mono (st : s ≤ t) (h : take t a = take t b) : take s a = take s b :=
  take_iff.mpr fun _ hi => take_iff.mp h _ (hi.trans_le st)

@[simp] theorem take_put (a : Path n A) (x : A) (ht : t < n) :
    take t (put a t x) = take t a := by
  refine take_iff.mpr (fun i hi => ?_)
  simp [get_put _ _ ht,hi.ne]

theorem take_next (ht : t < n) (x : A) :
    take (t+1) b = take (t+1) (put a t x) ↔ take t b = take t a ∧ get b t = x := by
  rw [take_iff,Nat.forall_lt_succ_right]
  simp only [get_put _ _ ht,↓reduceIte,take_iff]
  apply and_congr_left'
  exact forall_congr' fun i => forall_congr' fun hi => by simp [hi.ne]

variable [Fintype A]
abbrev Kernel (n : ℕ) (A : Type*) [Fintype A] := ℕ → Path n A → Law A

def prob (K : Kernel n A) (t : ℕ) (a : Path n A) :=
  ∏ s ∈ range t, (K s (take s a)).w (get a s)

theorem prob_nn (K : Kernel n A) (t : ℕ) (a : Path n A) : 0 ≤ prob K t a :=
  prod_nonneg (fun _ _ => Law.nn _ _)

theorem prob_known (K : Kernel n A) (h : take t a = take t b) : prob K t a = prob K t b := by
  refine prod_congr rfl fun s hs => ?_
  have e := mem_range.mp hs
  rw [take_mono e.le h,take_iff.mp h _ e]

theorem prob_step (K : Kernel n A) (t : ℕ) (a : Path n A) :
    prob K (t+1) a = prob K t a * (K t (take t a)).w (get a t) :=
  prod_range_succ ..

theorem prob_put (K : Kernel n A) (a : Path n A) (ht : t < n) (x : A) :
    prob K (t+1) (put a t x) = prob K t a * (K t (take t a)).w x := by
  rw [prob_step,prob_known K (take_put _ _ ht),take_put _ _ ht,get_put _ _ ht]
  simp

variable [DecidableEq A]

theorem split (ht : t < n) (a : Path n A) (f : Path n A → ℝ) :
    ∑ b ∈ fiber (take t) a, f b =
      ∑ x, ∑ b ∈ fiber (take (t+1)) (put a t x), f b := by
  rw [← sum_fiberwise_of_maps_to (fun b (_ : b ∈ fiber (take t) a) =>
    mem_univ (get b t)) f]
  refine sum_congr rfl fun x _ => sum_congr ?_ (fun _ _ => rfl)
  ext b
  simp only [fiber,mem_filter,mem_univ,true_and,take_next ht]

theorem total_at (K : Kernel n A) (ht : t ≤ n) (a : Path n A) :
    ∑ b ∈ fiber (take t) a, prob K n b = prob K t a := by
  induction ht using Nat.decreasingInduction generalizing a with
  | self =>
    have eq : fiber (take n) a = {a} := by ext b; simp [fiber]
    rw [eq,sum_singleton]
  | of_succ t h ih =>
    rw [split h]
    simp_rw [ih,prob_put _ _ h,← mul_sum,Law.total,mul_one]

def law (K : Kernel n A) : Law (Path n A) where
  w := prob K n
  nn := prob_nn K n
  total := by
    have h := total_at K (Nat.zero_le _) default
    simpa [fiber,prob] using h

theorem prefix_mass (K : Kernel n A) (ht : t ≤ n) (a : Path n A) :
    (law K).weight (fiber (take t) a) = prob K t a := total_at K ht a

theorem local_mean (K : Kernel n A) (ht : t < n) (a : Path n A) (f : A → ℝ) :
    (law K).localMean (fiber (take t) a) (fun b => f (get b t)) =
      (law K).weight (fiber (take t) a) * (K t (take t a)).mean f := by
  unfold Law.localMean Law.mean
  rw [split ht,prefix_mass K ht.le,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,← prob_put K a ht x,← prefix_mass K ht,Law.weight,sum_mul]
  refine sum_congr rfl fun b hb => ?_
  dsimp only
  rw [((take_next ht x).mp (mem_filter.mp hb).2).2]

end RotaPacking.Seq
