module
public import Mathlib.Data.Fintype.Perm
public import RotaRectangular.Packing.Live
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! A local switching bound for dense matchings. We charge one unit to
a future token each time a specified edge is used. At a minimum of the
sum of exponential charges, double counting possible exchanges bounds
the increase of this sum by a constant factor. -/
@[expose] public section
open Finset
namespace RotaPacking.BalanceSwap
/-- Hall's condition, and hence a perfect matching, from the two half-degree bounds. -/
theorem denseMatching {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : X → Finset Y) (B : Y → Finset X)
    (inc : ∀ x y, y ∈ A x ↔ x ∈ B y) (size : Fintype.card X = Fintype.card Y)
    (left : ∀ x, Fintype.card X ≤ 2 * (A x).card)
    (right : ∀ y, Fintype.card X ≤ 2 * (B y).card) :
    ∃ f : X → Y, Function.Bijective f ∧ ∀ x, f x ∈ A x := by
  classical
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion A).card := by
    intro s
    by_cases h : 2 * s.card ≤ Fintype.card X
    · by_cases hs : s.Nonempty
      · obtain ⟨x, hx⟩ := hs
        have hu : A x ⊆ s.biUnion A := fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
        have := card_le_card hu
        have := left x
        omega
      · simp [not_nonempty_iff_eq_empty.mp hs]
    · have he : s.biUnion A = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra hy
        have sub : B y ⊆ sᶜ := by
          intro x hx
          exact mem_compl.mpr fun hxs => hy (mem_biUnion.mpr ⟨x,hxs,(inc x y).mpr hx⟩)
        have le := card_le_card sub
        rw [card_compl] at le
        have := right y
        have hbound := card_le_univ s
        omega
      rw [he, card_univ, ← size]
      exact card_le_univ s
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, size⟩, hm⟩

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq X]

def hits (q : X → Y → ℕ) (f : X ≃ Y) := ∑ x, q x (f x)

omit [Fintype Y] in
theorem changeBound (q : X → Y → ℕ) (f : X ≃ Y) (a b : X) :
    hits q ((Equiv.swap a b).trans f) + q a (f a) ≤
    hits q f + (q a (f b) + q b (f a)) := by
  let g := (Equiv.swap a b).trans f
  have ga : g a = f b := by simp [g]
  have gb : g b = f a := by simp [g]
  have term (x : X) : q x (g x) + (if x = a then q a (f a) else 0) ≤
      q x (f x) + ((if x = a then q a (f b) else 0) +
        (if x = b then q b (f a) else 0)) := by
    by_cases ha : x = a
    · subst x; rw [ga,ite_eq_left rfl,ite_eq_left rfl]; omega
    by_cases hb : x = b
    · subst x; rw [gb,ite_eq_right ha,ite_eq_right ha,ite_eq_left rfl]; omega
    simp [g,Equiv.swap_apply_of_ne_of_ne ha hb,ha,hb]
  simpa [hits,sum_add_distrib,g] using sum_le_sum (s := univ) (fun x _ => term x)

theorem powerCost (a b r s : ℕ) (bound : b+r ≤ a+s) (hr : r ≤ 1) (hs : s ≤ 2) :
    2 * 2^b + 2^a * r ≤ 2 * 2^a + 7 * (2^a * s) := by
  by_cases hz : s = 0
  · subst s
    by_cases h : r = 0
    · subst r
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ a by omega)
      omega
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b+1 ≤ a by omega)
    rw [pow_succ] at this
    rw [show r = 1 by omega]; omega
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ a+2 by omega)
  rw [pow_add] at h
  have := Nat.mul_le_mul_left (2^a) hr
  have := Nat.mul_le_mul_left (2^a) (show 1 ≤ s by omega)
  omega

variable (w : I → ℕ) (q : I → X → Y → ℕ)
def value (f : X ≃ Y) (i : I) := w i * 2 ^ hits (q i) f
def cost (f : X ≃ Y) := ∑ i, value w q f i
def edge (f : X ≃ Y) (a b : X) := ∑ i, value w q f i * q i a (f b)

omit [Fintype Y] in
theorem localBound (f : X ≃ Y) (a b : X) (unit : ∀ i x y, q i x y ≤ 1)
    (opt : cost w q f ≤ cost w q ((Equiv.swap a b).trans f)) :
    edge w q f a a ≤ 7 * (edge w q f a b + edge w q f b a) := by
  have term (i : I) := Nat.mul_le_mul_left (w i) (powerCost _ _ _ _
    (changeBound (q i) f a b) (unit i a (f a)) (Nat.add_le_add (unit i a (f b)) (unit i b (f a))))
  have h (i : I) : 2 * value w q ((Equiv.swap a b).trans f) i +
      value w q f i * q i a (f a) ≤ 2 * value w q f i +
      7 * (value w q f i * q i a (f b) + value w q f i * q i b (f a)) := by
    unfold value
    convert term i using 1 <;> ring
  have le := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_add_distrib,← mul_sum] at le
  unfold cost at opt
  unfold edge
  omega

omit [DecidableEq X] in
theorem edgeSum (f : X ≃ Y) (unit : ∀ i x, ∑ y, q i x y ≤ 1) (a : X) :
    ∑ b, edge w q f a b ≤ cost w q f := by
  unfold edge cost
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,f.sum_comp (q i a)]
  exact (Nat.mul_le_mul_left _ (unit i a)).trans (by simp)

omit [Fintype Y] [DecidableEq X] in
theorem charge (f : X ≃ Y) (bound : (∑ a, edge w q f a a) ≤ 28 * cost w q f) :
    cost w q f ≤ 2^57 * ∑ i, w i := by
  have h (i : I) : 56 * value w q f i ≤
      (56*2^56)*w i + value w q f i * hits (q i) f := by
    by_cases small : hits (q i) f ≤ 56
    · have hh := Nat.mul_le_mul_left (w i)
        (Nat.pow_le_pow_right (show 0 < 2 by decide) small)
      unfold value
      rw [show 56*2^56*w i = 56*(w i * 2^56) by ring]
      exact le_add_right (Nat.mul_le_mul_left 56 hh)
    · have := Nat.mul_le_mul_left (value w q f i) (show 56 ≤ hits (q i) f by omega)
      rw [mul_comm 56]; exact le_add_left this
  have total := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_add_distrib,← mul_sum] at total
  unfold edge cost at bound
  rw [sum_comm] at bound
  simp only [← mul_sum] at bound
  unfold hits at total
  unfold cost
  omega
theorem balanced [DecidableEq Y] (A : X → Finset Y) (B : Y → Finset X)
    (inc : ∀ x y, y ∈ A x ↔ x ∈ B y) (size : Fintype.card X = Fintype.card Y)
    (pos : 0 < Fintype.card X)
    (left : ∀ x, 3 * Fintype.card X ≤ 4 * (A x).card)
    (right : ∀ y, 3 * Fintype.card X ≤ 4 * (B y).card)
    (unit : ∀ i x, ∑ y, q i x y ≤ 1) :
    ∃ f : X ≃ Y, (∀ x, f x ∈ A x) ∧ cost w q f ≤ 2^57 * ∑ i, w i := by
  classical
  obtain ⟨g,bij,ok⟩ := denseMatching A B inc size (fun x => by have := left x; omega)
    (fun y => by have := right y; omega)
  let L := univ.filter fun f : X ≃ Y => ∀ x, f x ∈ A x
  obtain ⟨f,hf,opt⟩ := exists_min_image L (cost w q)
    ⟨Equiv.ofBijective g bij,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  have valid := (mem_filter.mp hf).2
  refine ⟨f,valid,charge w q f ?_⟩
  have line (a : X) : Fintype.card X * edge w q f a a ≤
      14 * ((∑ b, edge w q f a b) + ∑ b, edge w q f b a) := by
    let D := (A a).map f.symm.toEmbedding
    let S := D ∩ B (f a)
    have cnt : Fintype.card X ≤ 2 * S.card := by
      have t : D.card = (A a).card := card_map _
      have := card_union_add_card_inter D (B (f a))
      have := card_le_univ (D ∪ B (f a))
      have := left a
      have := right (f a)
      unfold S
      omega
    have single (b : X) (hb : b ∈ S) :
        edge w q f a a ≤ 7 * (edge w q f a b + edge w q f b a) := by
      apply localBound w q f a b (fun i x y =>
        (single_le_sum (f := q i x) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans (unit i x))
      apply opt
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x
      obtain ⟨hb₁,hb₂⟩ := mem_inter.mp hb
      by_cases xa : x = a
      · obtain ⟨y,hy,e⟩ := mem_map.mp hb₁
        change f.symm y = b at e
        simpa [xa,← e] using hy
      by_cases xb : x = b
      · simpa [xb] using (inc b (f a)).mpr hb₂
      simpa [Equiv.swap_apply_of_ne_of_ne xa xb] using valid x
    have le := (sum_le_sum single).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _))
    rw [sum_const, Nat.nsmul_eq_mul,← mul_sum, sum_add_distrib] at le
    apply (Nat.mul_le_mul_right _ cnt).trans
    rw [mul_assoc]; omega
  have le := sum_le_sum (s := univ) fun a _ => line a
  rw [← mul_sum,← mul_sum,sum_add_distrib, sum_comm (f := fun a b => edge w q f b a)] at le
  have ub := sum_le_sum (s := univ) fun a _ => edgeSum w q f unit a
  rw [sum_const,card_univ,Nat.nsmul_eq_mul] at ub
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_left_comm _ 28]
  omega

end RotaPacking.BalanceSwap
