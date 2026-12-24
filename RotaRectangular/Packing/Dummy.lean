module

public import RotaRectangular.Packing.SwitchScale

/-! A statistic of dummy partners changes by at most the cycle length.
The weighted sum of this statistic is a sum of edge numerators. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d : ℕ} {f : (E ≃ Y) → ℝ}

def partners (D : Finset E) (M : E ≃ Y) := D.image M

def count (D : Finset E) (T : Finset Y) (M : E ≃ Y) := hits T (partners D M)

def target (P : Matrix E Y ℝ) (D : Finset E) (T : Finset Y) :=
  ∑ x ∈ D, ∑ y ∈ T, P x y

omit [Fintype E] [Fintype Y] [DecidableEq E] in
theorem count_rows (D : Finset E) (T : Finset Y) (M : E ≃ Y) :
    count D T M = ∑ x ∈ D, bit (M x ∈ T) := by
  have eq : T ∩ partners D M = (partners D M).filter (· ∈ T) := by
    ext y
    simp [and_comm]
  rw [count,hits,eq,← sum_boole,partners,sum_image M.injective.injOn]
  apply sum_congr rfl
  intro i _
  by_cases h : M i ∈ T <;> simp [h]

omit [Fintype E] [Fintype Y] in
theorem count_switch (D : Finset E) (T : Finset Y) (M : E ≃ Y) (x : E) (p : Fin (d+1) → E) :
    |count D T (switch x p M) - count D T M| ≤ (d : ℝ) + 2 := by
  let V := insert x (List.ofFn p).toFinset
  have card : V.card ≤ d+2 := by
    refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
    exact (List.toFinset_card_le _).trans_eq List.length_ofFn
  rw [count_rows,count_rows,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i ∈ D, (if i ∈ V then (1 : ℝ) else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ V
      · simp only [hi,↓reduceIte]
        unfold bit
        split_ifs <;> norm_num
      · simp only [hi,↓reduceIte]
        simp only [V,mem_insert,List.mem_toFinset,not_or] at hi
        rw [switch,Equiv.trans_apply,rotate_fix _ _ hi.1 hi.2,sub_self,abs_zero]
    _ ≤ _ := by
      rw [sum_boole]
      exact_mod_cast ((card_le_card (show (D.filter (· ∈ V)) ⊆ V
        from fun _ hi => (mem_filter.mp hi).2)).trans card)

omit [Fintype E] [Fintype Y] [DecidableEq E] in
theorem count_edges (D : Finset E) (T : Finset Y) (M : E ≃ Y) :
    count D T M = ∑ x ∈ D, ∑ y ∈ T, bit (M x = y) := by
  rw [count_rows]
  refine sum_congr rfl fun i _ => ?_
  simp [bit,eq_comm (a := M i)]

theorem part_empty (P : Matrix E Y ℝ) (f : (E ≃ Y) → ℝ) (τ : E → Y) :
    part P f (Frozen ∅ τ) = totalWeight P f := by simp [part,Frozen,totalWeight]

theorem edge_numerators (P : Matrix E Y ℝ) (f : (E ≃ Y) → ℝ) (D : Finset E) (T : Finset Y) :
    (∑ M, matchingWeight P M * f M * count D T M) =
      ∑ x ∈ D, ∑ y ∈ T, part P f (present ∅ (fun _ => y) x y) := by
  simp only [count_edges,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun M _ => ?_
  simp [present,Frozen,mul_right_comm]

end RotaPacking.Walk
