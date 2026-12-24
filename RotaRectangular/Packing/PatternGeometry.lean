module

public import RotaRectangular.Packing.PatternExistence

/-! Consequences of the chosen pattern. The number of active steps
remaining is bounded by the number of rows remaining, independently
of the order in which holes occur. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design

variable {n m t : ℕ} {p : Fin n → ℝ} {I : Finset (Fin n)} {A : Pattern n m}
  {d : Scheme n} {z r B : ℝ} {i o : Fin n} {j l : Fin m}

def scale (n : ℕ) (r : ℝ) (t : ℕ) := max r ((n:ℝ)-t)

theorem rank_lipschitz (A : Pattern n m) (j : Fin m) {u : ℕ} (le : t ≤ u) (endtime : u ≤ n) :
    degree A u j ≤ degree A t j ∧ degree A t j ≤ degree A u j + (u-t) := by
  induction le with
  | refl => simp
  | @step u hu ih =>
    obtain ⟨low,high⟩ := ih (by omega)
    have e := degree_step A (⟨u,endtime⟩ : Fin n) j
    change degree A u.succ j = degree A u j - _ at e
    rw [e]
    clear e
    have hu' : t ≤ u := hu
    split <;> omega

theorem rank_window (h : Heights A r) (le : t ≤ n) (j : Fin m) :
    scale n r t / 2 ≤ degree A t j ∧ (degree A t j:ℝ) ≤ 3 * scale n r t := by
  obtain ⟨lo,hi⟩ := rank_lipschitz A j le le_rfl
  have left := (h.low j).trans (Nat.cast_le.mpr lo)
  have right := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_add,Nat.cast_sub le] at right
  have low := Nat.cast_le (α:=ℝ) |>.mpr (degree_ge A t j)
  rw [Nat.cast_sub le] at low
  unfold scale
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),max_le_iff]
    constructor <;> linarith [h.pos]
  · linarith [le_max_left r ((n:ℝ)-t),le_max_right r ((n:ℝ)-t),h.high j,h.pos]

theorem late_card (positive : ∀ i ∉ I, 0 < d.h i) (j : Fin m) :
    (late A I j).card ≤ offset (charge A d.h j) n := by
  rw [offset_full]
  have sum : ∑ _ ∈ late A I j, (1:ℕ) = (late A I j).card := by simp
  rw [← sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (f:=charge A d.h j) (subset_univ _))
  intro i hi
  obtain ⟨out,hole⟩ := mem_late.mp hi
  rw [charge,ite_eq_left hole]
  exact positive i out

theorem width_gap (A : Pattern n m) (le : m ≤ n) (i : Fin n) :
    slots A i = (n-m) + (holesAt A i).card := by
  have eq : (holesAt A i).card + (A i).card = m := by simp [holesAt,card_compl_add_card]
  unfold slots
  omega

theorem slack_eq (A : Pattern n m) (i : Fin n) :
    slack A i = ((n:ℝ)-m)/n + Main.density A i := by
  have eq : ((holesAt A i).card:ℝ) + (A i).card = m := by
    exact_mod_cast (show (holesAt A i).card + (A i).card = m by simp [holesAt,card_compl_add_card])
  have np : 0 < (n:ℝ) := by exact_mod_cast i.isLt.pos
  unfold slack Main.density fraction
  field_simp
  linarith

namespace Shape

variable (h : Shape A p I d z r B)
include h

theorem heights (width : m < n) (rp : 0 < r) (small : B ≤ r/2000)
    (positive : ∀ i ∉ I, 0 < d.h i) : Heights A r := by
  refine ⟨rp,width,?_,?_⟩
  · intro j
    rw [degree_holes A I,Nat.cast_add]
    linarith [(abs_le.mp (h.cols j)).1,Nat.cast_nonneg (α:=ℝ) (late A I j).card]
  · intro j
    have bd := (Nat.cast_le.mpr (late_card positive j)).trans (h.budget j)
    rw [degree_holes A I,Nat.cast_add]
    linarith [(abs_le.mp (h.cols j)).2]

theorem size (width : (n:ℝ)/2 ≤ m) (le : m ≤ n) (pi : 0 ≤ p i) :
    p i/4 ≤ Main.density A i ∧ Main.density A i ≤ 2*p i := by
  have np : 0 < (n:ℝ) := by exact_mod_cast i.isLt.pos
  obtain ⟨low,hi⟩ := abs_le.mp (h.rows i)
  have l := mul_le_mul_of_nonneg_right width pi
  have u := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr le) pi
  unfold Main.density fraction
  rw [le_div_iff₀ np,div_le_iff₀ np]
  constructor <;> nlinarith

end Shape
end RotaPacking.Design
