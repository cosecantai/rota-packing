module

public import RotaRectangular.Packing.Finite

/-! Bernoulli hole patterns. All estimates use just the product
inclusion moments of a row, a pair of rows, a column or a pair of
columns. The active pattern is the complement of the hole matrix. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main

namespace RotaPacking.Design

variable {n m : ℕ} {p : Fin n → ℝ} {i o : Fin n} {j l : Fin m}

def active (W : Pattern n m) : Pattern n m := fun i => (W i)ᶜ

def col (W : Pattern n m) (j : Fin m) := univ.filter (fun i => j ∈ W i)

@[simp] theorem holes_active (W : Pattern n m) (i : Fin n) : holesAt (active W) i = W i := by
  simp [holesAt,active]

@[simp] theorem mem_col {W : Pattern n m} : i ∈ col W j ↔ j ∈ W i := by simp [col]

theorem early_col (W : Pattern n m) (I : Finset (Fin n)) (j : Fin m) :
    Late.early (active W) I j = I ∩ col W j := by ext; simp

variable (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)

def rows (m : ℕ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : Fin n) :=
  coins (fun _ : Fin m => p i) (fun _ => hp i)

def random (m : ℕ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : Law (Pattern n m) :=
  Law.independent (X:=fun _ : Fin n => Finset (Fin m)) (rows m hp)

theorem product (I : Finset (Fin n)) (E : Fin n → Finset (Fin m) → Prop) :
    (random m hp).pr (fun W => ∀ i ∈ I, E i (W i)) = ∏ i ∈ I, (rows m hp i).pr (E i) :=
  Law.pr_independent (X:=fun _ : Fin n => Finset (Fin m)) (rows m hp) I E

theorem row_inclusion (i : Fin n) (S : Finset (Fin m)) :
    (rows m hp i).pr (fun U => S ⊆ U) = (p i)^S.card := by
  simpa [rows] using coins_marks (fun _ : Fin m => p i) (fun _ => hp i) S (subset_univ _)

theorem row_marks (m : ℕ) (i : Fin n) :
    Marks (random m hp) (fun W => W i) (fun _ => p i) univ := by
  intro S _
  simpa [row_inclusion] using product hp {i} (fun _ U => S ⊆ U)

theorem row_pair (m : ℕ) (ne : i ≠ o) :
    Marks (random m hp) (fun W => W i ∩ W o) (fun _ => p i * p o) univ := by
  intro S _
  simpa [subset_inter_iff,row_inclusion,ne,mul_pow] using
    product hp {i,o} (fun _ U => S ⊆ U)

theorem column_marks (j : Fin m) :
    Marks (random m hp) (fun W => col W j) p univ := by
  intro I _
  have eq (W : Pattern n m) : I ⊆ col W j ↔ ∀ i ∈ I, {j} ⊆ W i := by
    simp [Finset.subset_iff]
  simp_rw [eq]
  rw [product hp I (fun _ U => {j} ⊆ U)]
  simp_rw [row_inclusion,card_singleton,pow_one]

theorem column_pair (ne : j ≠ l) :
    Marks (random m hp) (fun W => col W j ∩ col W l) (fun i => (p i)^2) univ := by
  intro I _
  have eq (W : Pattern n m) : I ⊆ col W j ∩ col W l ↔ ∀ i ∈ I, {j,l} ⊆ W i := by
    simp [Finset.subset_iff]
  simp_rw [eq]
  rw [product hp I (fun _ U => {j,l} ⊆ U)]
  simp_rw [row_inclusion,show ({j,l} : Finset (Fin m)).card = 2 by simp [ne]]

theorem charged_sum (d : Late.Scheme n) (W : Pattern n m) (j : Fin m) :
    (Late.offset (Late.charge (active W) d.h j) n:ℝ) =
      mass (fun i => (d.h i : ℝ)) (col W j) := by
  rw [Late.offset_full,Nat.cast_sum,mass,col,sum_filter]
  apply sum_congr rfl
  intro i _
  simp [Late.charge]

end RotaPacking.Design
