module

public import RotaRectangular.Packing.Rotate
public import Mathlib.Data.Fintype.Perm
public import RotaRectangular.Packing.SimplePaths

/-! Pair weighted cycles with their reversals, with arbitrary frozen
edges and an arbitrary tilt on the matching weight. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} {d : ℕ} {F : Finset E} {x : E} {y : Y}
  {τ : E → Y} {M : E ≃ Y} {p : Fin (d+1) → E}

def Frozen (F : Finset E) (τ : E → Y) (M : E ≃ Y) := ∀ a ∈ F, M a = τ a

def present (F : Finset E) (τ : E → Y) (x : E) (y : Y) (M : E ≃ Y) :=
  Frozen F τ M ∧ M x = y

def absent (F : Finset E) (τ : E → Y) (x : E) (y : Y) (M : E ≃ Y) :=
  Frozen F τ M ∧ M x ≠ y

def Inward (F : Finset E) (τ : E → Y) (x : E) (y : Y)
    (M : E ≃ Y) (p : Fin (d+1) → E) :=
  absent F τ x y M ∧ Simple F x x p ∧ M (p 0) = y

def Outward (F : Finset E) (τ : E → Y) (x : E) (y : Y)
    (M : E ≃ Y) (p : Fin (d+1) → E) :=
  present F τ x y M ∧ Simple F x x p

theorem simple_cons {q : Fin d → E} {z : E} (free : z ∉ F) (ne : z ≠ x) :
    Simple F x x (Fin.cons z q) ↔ Simple F z x q := by
  have inject : Function.Injective (Fin.cons z q) ↔ z ∉ List.ofFn q ∧ Function.Injective q := by
    rw [← List.nodup_ofFn,List.ofFn_cons,List.nodup_cons,List.nodup_ofFn]
  constructor
  · rintro ⟨inj,h⟩
    obtain ⟨out,inj'⟩ := inject.mp inj
    refine ⟨inj',fun i => ?_⟩
    have hi := h i.succ
    rw [Fin.cons_succ] at hi
    exact ⟨hi.1,fun eq => out (List.mem_ofFn.mpr ⟨i,eq⟩),hi.2.2⟩
  · rintro ⟨inj,h⟩
    refine ⟨inject.mpr ⟨?_,inj⟩,fun i => ?_⟩
    · intro mem
      obtain ⟨i,eq⟩ := List.mem_ofFn.mp mem
      exact (h i).2.1 eq
    · cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (show z ∉ F ∧ z ≠ x ∧ z ≠ x from ⟨free,ne,ne⟩)
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨(h i).1,(h i).2.2,(h i).2.2⟩

variable [DecidableEq E]

theorem frozen_switch (f : Frozen F τ M) (free : x ∉ F) (ok : Simple F x x p) :
    Frozen F τ (switch x p M) :=
  fun _ ha => (switch_fixed _ ok free ha).trans (f _ ha)

theorem outward_iff (free : x ∉ F) :
    Outward F τ x y M p ↔ Inward F τ x y (switch x p M) (back p) := by
  constructor
  · rintro ⟨⟨fixed,hy⟩,ok⟩
    refine ⟨⟨frozen_switch fixed free ok,?_⟩,ok.reverse,?_⟩
    · rw [switch_at M ok,← hy]
      exact fun h => (ok.2 0).2.1 (M.injective h)
    · rw [← switch_at _ ok.reverse,switch_back,hy]
  · rintro ⟨⟨fixed,_⟩,ok,hy⟩
    have f := frozen_switch fixed free ok
    rw [switch_back] at f
    rw [← switch_at _ ok,switch_back] at hy
    exact ⟨⟨f,hy⟩,by simpa only [back_back] using ok.reverse⟩

def reversePair (x : E) (a : (E ≃ Y) × (Fin (d+1) → E)) :=
  (switch x a.2 a.1,back a.2)

theorem pair_involution (x : E) :
    Function.Involutive (@reversePair E Y d _ x) := by
  rintro ⟨M,p⟩
  simp [reversePair,switch_back]

variable [Fintype E] [Fintype Y] [DecidableEq Y]

def link (P : Matrix E Y ℝ) (x : E) (M : E ≃ Y) (p : Fin (d+1) → E) :=
  matchingWeight P M * cost (directed P M) x x p

omit [Fintype Y] [DecidableEq E] [DecidableEq Y] in
theorem link_nn {P : Matrix E Y ℝ} (nn : ∀ a b, 0 ≤ P a b)
    (x : E) (M : E ≃ Y) (p : Fin (d+1) → E) : 0 ≤ link P x M p :=
  mul_nonneg (weight_nn nn M) (cost_nn (fun _ _ => nn _ _) x x p)

/-- The exact double count, prior to comparing the endpoint tilts. -/
theorem switched_sum (P : Matrix E Y ℝ) (τ : E → Y) (y : Y) (free : x ∉ F)
    (f : (E ≃ Y) → ℝ) (d : ℕ) :
    (∑ M, ∑ p : Fin (d+1) → E, link P x M p * bit (Outward F τ x y M p) * f M) =
    ∑ M, ∑ p : Fin (d+1) → E, link P x M p * bit (Inward F τ x y M p) *
      f (switch x p M) := by
  let e := (pair_involution (Y := Y) (d := d) x).toPerm
  let l (a : (E ≃ Y) × (Fin (d+1) → E)) :=
    link P x a.1 a.2 * bit (Outward F τ x y a.1 a.2) * f a.1
  let r (a : (E ≃ Y) × (Fin (d+1) → E)) :=
    link P x a.1 a.2 * bit (Inward F τ x y a.1 a.2) * f (switch x a.2 a.1)
  have pair (a : (E ≃ Y) × (Fin (d+1) → E)) : l a = r (e a) := by
    rcases a with ⟨M,p⟩
    change link P x M p * bit (Outward F τ x y M p) * f M =
      link P x (switch x p M) (back p) * bit (Inward F τ x y (switch x p M) (back p)) *
        f (switch x (back p) (switch x p M))
    rw [switch_back,← outward_iff free]
    by_cases ok : Outward F τ x y M p
    · rw [link,detailed_balance P M ok.2]
      rfl
    · simp [bit_no ok]
  have sum := Fintype.sum_equiv e l r pair
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at sum
  exact sum

omit [Fintype Y] [DecidableEq Y] [DecidableEq E] in
theorem outward_total (P : Matrix E Y ℝ) (F : Finset E) (τ : E → Y) (x : E) (y : Y)
    (M : E ≃ Y) (d : ℕ) :
    (∑ p : Fin (d+1) → E, link P x M p * bit (Outward F τ x y M p)) =
      matchingWeight P M * bit (present F τ x y M) * simpleCost (directed P M) F (d+1) x x := by
  rw [simpleCost,mul_sum]
  exact sum_congr rfl fun p _ => by rw [link,Outward,bit_and]; ring

omit [Fintype Y] [DecidableEq Y] [DecidableEq E] in
theorem inward_total (P : Matrix E Y ℝ) (τ : E → Y) (x : E) (y : Y)
    (free : ∀ i ∈ F, τ i ≠ y) (M : E ≃ Y) (d : ℕ) :
    (∑ p : Fin (d+1) → E, link P x M p * bit (Inward F τ x y M p)) =
      matchingWeight P M * bit (absent F τ x y M) * P x y *
        simpleCost (directed P M) F d (M.symm y) x := by
  by_cases ok : absent F τ x y M
  · let z := M.symm y
    have mz : M z = y := M.apply_symm_apply _
    have out : z ∉ F := fun hz => free z hz ((ok.1 z hz).symm.trans mz)
    have ne : z ≠ x := fun e => ok.2 (e ▸ mz)
    rw [sum_cons,sum_eq_single_of_mem z (mem_univ _)]
    · rw [simpleCost,mul_sum]
      apply sum_congr rfl
      intro q _
      rw [link,cost_cons,Inward,Fin.cons_zero,simple_cons out ne]
      have eq : directed P M x z = P x y := congrArg (P x) mz
      rw [eq,bit_yes ok]
      simp only [ok,mz,true_and,and_true]
      unfold z
      ring
    · intro a _ hn
      have ne' : M a ≠ y := fun eq => hn (M.injective (eq.trans mz.symm))
      simp [Inward,ne']
  · simp [Inward,ok]

end RotaPacking.Walk
