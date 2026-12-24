module

public import RotaRectangular.Packing.Walk

/-! Removing forbidden visits and internal collisions from long walks.
The estimate also applies to a walk whose endpoints agree. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E : Type*} [Fintype E] [DecidableEq E] {W : Matrix E E ℝ}
  {B J ε : ℝ} {h d : ℕ}

/-- J is the stationary mass, B bounds every positive power entry, and
powers of length at least h are within ε of stationarity. -/
structure Mixed (W : Matrix E E ℝ) (B J ε : ℝ) (h : ℕ) : Prop where
  nn : ∀ i j, 0 ≤ W i j
  maxEntry : ∀ k, 0 < k → ∀ i j, (W ^ k) i j ≤ B
  mix : ∀ k, h ≤ k → ∀ i j, |(W ^ k) i j - J| ≤ ε
  error : ε ≤ J
  bnn : 0 ≤ B
  jnn : 0 ≤ J

def cap (B J : ℝ) (h k : ℕ) := if h ≤ k then 2 * J else B

namespace Mixed

variable (m : Mixed W B J ε h)
include m

theorem cap_nn (k : ℕ) : 0 ≤ cap B J h k := by
  unfold cap
  split
  · exact mul_nonneg (by norm_num) m.jnn
  · exact m.bnn

theorem capped (k : ℕ) (pos : 0 < k) (i j : E) : (W ^ k) i j ≤ cap B J h k := by
  unfold cap
  split
  · rename_i hk
    linarith [(abs_le.mp (m.mix k hk i j)).2,m.error]
  · exact m.maxEntry k pos i j

theorem pair (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (long : 2 * h ≤ i + j)
    (x y z : E) : (W ^ i) x y * (W ^ j) y z ≤ B * (2*J) := by
  by_cases h' : h ≤ j
  · have le := m.capped j hj y z
    rw [cap,ite_eq_left h'] at le
    exact mul_le_mul (m.maxEntry i hi x y) le (power_nn m.nn _ _ _) m.bnn
  · have le := m.capped i hi x y
    rw [cap,ite_eq_left (show h ≤ i by omega)] at le
    rw [mul_comm B]
    exact mul_le_mul le (m.maxEntry j hj y z) (power_nn m.nn _ _ _)
      (mul_nonneg (by norm_num) m.jnn)

theorem return_bound (i j : ℕ) (_hi : 0 < i) (hj : 0 < j) (long : 2 * h ≤ i + j)
    (x y : E) : cap B J h i * (W ^ j) x y ≤ B * (2*J) := by
  unfold cap
  split
  · rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (m.maxEntry j hj x y) (mul_nonneg (by norm_num) m.jnn)
  · have le := m.capped j hj x y
    rw [cap,ite_eq_left (show h ≤ j by omega)] at le
    exact mul_le_mul_of_nonneg_left le m.bnn

theorem hit_time (long : 2*h ≤ d+1) (x y a : E) (i : Fin d) :
    ∑ p : Fin d → E, cost W x y p * bit (p i = a) ≤ B * (2*J) := by
  rw [visit]
  exact m.pair _ _ (by omega) (by omega) (by omega) _ _ _

theorem repeat_time (long : 2*h ≤ d+1) (x y : E) (i j : Fin d) :
    ∑ p : Fin d → E, cost W x y p * bit (i < j ∧ p j = p i) ≤ B * (2*J) := by
  by_cases lt : i < j
  · simp only [lt,true_and]
    exact (collision m.nn x y i j lt (fun z => m.capped _ (by omega) z z)).trans
      (m.return_bound _ _ (by omega) (by omega) (by omega) x y)
  · simp only [lt,false_and,bit_no (show ¬ False from id),mul_zero,sum_const_zero]
    exact mul_nonneg m.bnn (mul_nonneg (by norm_num) m.jnn)

end Mixed

omit [Fintype E] in
theorem bad_indicator (F : Finset E) (x y : E) (p : Fin d → E) :
    1 - bit (Simple F x y p) ≤
      (∑ i, ∑ a ∈ insert x (insert y F), bit (p i = a)) +
      ∑ i, ∑ j, bit (i < j ∧ p j = p i) := by
  let V := insert x (insert y F)
  have nn (i : Fin d) : 0 ≤ ∑ a ∈ V, bit (p i = a) := sum_nonneg fun _ _ => bit_nn _
  have nn' (i : Fin d) : 0 ≤ ∑ j, bit (i < j ∧ p j = p i) := sum_nonneg fun _ _ => bit_nn _
  by_cases ok : Simple F x y p
  · rw [bit_yes ok,sub_self]
    exact add_nonneg (sum_nonneg fun i _ => nn i) (sum_nonneg fun i _ => nn' i)
  rw [bit_no ok,sub_zero]
  by_cases hit : ∃ i, p i ∈ V
  · obtain ⟨i,hi⟩ := hit
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ => nn' j)
    refine le_trans ?_ (single_le_sum (fun j _ => nn j) (mem_univ i))
    exact (bit_yes (rfl : p i = p i)).symm.trans_le
      (single_le_sum (fun a _ => bit_nn (p i = a)) hi)
  · have rep : ∃ i j, i < j ∧ p j = p i := by
      by_contra! none
      apply ok
      constructor
      · intro i j eq
        rcases lt_trichotomy i j with lt|eq'|gt
        · exact (none _ _ lt eq.symm).elim
        · exact eq'
        · exact (none _ _ gt eq).elim
      · intro i
        have hi : p i ∉ V := fun hi => hit ⟨i,hi⟩
        simp [V] at hi
        exact ⟨hi.2.2,hi.1,hi.2.1⟩
    obtain ⟨i,j,lt,eq⟩ := rep
    refine le_add_of_nonneg_of_le (sum_nonneg fun j _ => nn j) ?_
    refine le_trans ?_ (single_le_sum (fun j _ => nn' j) (mem_univ i))
    exact (bit_yes (show i < j ∧ p j = p i from ⟨lt,eq⟩)).symm.trans_le
      (single_le_sum (fun j _ => bit_nn (i < j ∧ p j = p i)) (mem_univ j))

theorem sum_bad {Ω I J : Type*} [Fintype Ω] (s : Finset I) (u : Finset J)
    (f : Ω → ℝ) (b : I → J → Ω → ℝ) {c : ℝ}
    (bound : ∀ i j, ∑ p, f p * b i j p ≤ c) :
    ∑ p, f p * (∑ i ∈ s, ∑ j ∈ u, b i j p) ≤ s.card * (u.card * c) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have eq : (s.card : ℝ) * (u.card * c) = ∑ _i ∈ s, ∑ _j ∈ u, c := by simp
  rw [eq]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact sum_le_sum fun j _ => bound i j

/-- Explicit additive error in the simple-path estimate. -/
def loss (B J : ℝ) (f d : ℕ) :=
  (d : ℝ) * (f + 2) * (B * (2*J)) + (d : ℝ) * d * (B * (2*J))

theorem Mixed.simple_diff (m : Mixed W B J ε h) (long : 2*h ≤ d+1)
    (F : Finset E) (x y : E) :
    (W ^ (d+1)) x y - simpleCost W F d x y ≤ loss B J F.card d := by
  let V := insert x (insert y F)
  let v (p : Fin d → E) := ∑ i, ∑ a ∈ V, bit (p i = a)
  let r (p : Fin d → E) := ∑ i, ∑ j, bit (i < j ∧ p j = p i)
  have le (p : Fin d → E) : cost W x y p - cost W x y p * bit (Simple F x y p) ≤
      cost W x y p * v p + cost W x y p * r p := by
    simpa only [mul_sub,mul_one,mul_add] using
      mul_le_mul_of_nonneg_left (bad_indicator F x y p) (cost_nn m.nn x y p)
  rw [← total,simpleCost,← sum_sub_distrib]
  refine (sum_le_sum (fun p _ => le p)).trans ?_
  rw [sum_add_distrib]
  have seen := sum_bad univ V (cost W x y) (fun i a p => bit (p i = a))
    (fun i a => m.hit_time long x y a i)
  have again := sum_bad univ univ (cost W x y) (fun i j p => bit (i < j ∧ p j = p i))
    (m.repeat_time long x y)
  have sz : (V.card : ℝ) ≤ F.card + 2 := by
    have b1 := card_insert_le x (insert y F)
    have b2 := card_insert_le y F
    exact_mod_cast (show V.card ≤ F.card + 2 by unfold V; omega)
  simp only [card_univ,Fintype.card_fin] at seen again
  have nn := mul_nonneg m.bnn (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m.jnn)
  unfold loss
  rw [mul_assoc (d : ℝ) ((F.card : ℝ) + 2),mul_assoc (d : ℝ) (d : ℝ)]
  exact add_le_add (seen.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right sz nn) (Nat.cast_nonneg d))) again

theorem Mixed.simple_bounds (m : Mixed W B J ε h) (long : 2*h ≤ d+1)
    (F : Finset E) (x y : E) :
    J - ε - loss B J F.card d ≤ simpleCost W F d x y ∧ simpleCost W F d x y ≤ J + ε := by
  have le : simpleCost W F d x y ≤ (W ^ (d+1)) x y := by
    rw [← total]
    apply sum_le_sum
    intro p _
    have b : bit (Simple F x y p) ≤ 1 := by unfold bit; split <;> norm_num
    exact mul_le_of_le_one_right (cost_nn m.nn x y p) b
  have b := abs_le.mp (m.mix (d+1) (by omega) x y)
  constructor <;> linarith [m.simple_diff long F x y]

end RotaPacking.Walk
