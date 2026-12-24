module

public import RotaRectangular.Packing.Edge

/-! The weighted matching probability law. The joint estimates allow
a previously frozen partial matching and distinguish incompatible edges. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {x : E} {y : Y} {τ : E → Y} {F S : Finset E}
  {f : (E ≃ Y) → ℝ} {d l : ℕ} {B J η : ℝ}

def totalWeight (P : Matrix E Y ℝ) (f : (E ≃ Y) → ℝ) :=
  ∑ M, matchingWeight P M * f M

theorem Stochastic.total_pos (s : Stochastic P) (pos : ∀ M, 0 < f M) :
    0 < totalWeight P f := by
  obtain ⟨M,hM⟩ := s.positive
  exact sum_pos' (fun N _ => mul_nonneg (weight_nn s.nn N) (pos _).le)
    ⟨M,mem_univ _,mul_pos hM (pos M)⟩

def tiltedLaw (s : Stochastic P) (f : (E ≃ Y) → ℝ) (pos : ∀ M, 0 < f M) : Law (E ≃ Y) where
  w M := matchingWeight P M * f M / totalWeight P f
  nn M := div_nonneg (mul_nonneg (weight_nn s.nn M) (pos _).le) (s.total_pos pos).le
  total := by
    simp_rw [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (s.total_pos pos).ne'

def matching (s : Stochastic P) := tiltedLaw s (fun _ => 1) (fun _ => one_pos)

theorem tilted_pr (s : Stochastic P) (pos : ∀ M, 0 < f M) (A : (E ≃ Y) → Prop) :
    (tiltedLaw s f pos).pr A = part P f A / totalWeight P f := by
  unfold Law.pr Law.mean part
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro M _
  change matchingWeight P M * f M / totalWeight P f * bit (A M) = _
  ring

theorem matching_pr (s : Stochastic P) (A : (E ≃ Y) → Prop) :
    (matching s).pr A = part P (fun _ => 1) A / totalWeight P (fun _ => 1) :=
  tilted_pr s _ A

theorem edge_error (r : Regular P B J) (t : Band B J η l d)
    (size : F.card ≤ l) (free : x ∉ F) (outside : ∀ i ∈ F, τ i ≠ y) :
    |(matching r.toStochastic).pr (present F τ x y) -
      P x y * (matching r.toStochastic).pr (Frozen F τ)| ≤
      (4*η + 3*B) * (P x y * (matching r.toStochastic).pr (Frozen F τ)) := by
  have den := r.toStochastic.total_pos (f := fun _ => 1) (fun _ => one_pos)
  rw [matching_pr,matching_pr,← mul_div_assoc,← sub_div,abs_div,abs_of_pos den,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (edge_marginal r t size free outside) den.le

omit [Fintype E] [Fintype Y] [DecidableEq Y] in
theorem frozen_insert (F : Finset E) (x : E) (τ : E → Y) :
    Frozen (insert x F) τ = present F τ x (τ x) := by
  funext M
  apply propext
  simp [Frozen,present,and_comm]

theorem edge_interval (r : Regular P B J) (t : Band B J η l d)
    (size : F.card ≤ l) (free : x ∉ F) (outside : ∀ i ∈ F, τ i ≠ τ x) :
    ((1 - (4*η + 3*B)) * P x (τ x)) * (matching r.toStochastic).pr (Frozen F τ) ≤
      (matching r.toStochastic).pr (Frozen (insert x F) τ) ∧
    (matching r.toStochastic).pr (Frozen (insert x F) τ) ≤
      ((1 + (4*η + 3*B)) * P x (τ x)) * (matching r.toStochastic).pr (Frozen F τ) := by
  rw [frozen_insert]
  have le := abs_le.mp (edge_error r t size free outside)
  constructor <;> linarith [le.1,le.2]

theorem joint_edges (r : Regular P B J) (t : Band B J η l d) (small : 4*η + 3*B ≤ 1)
    (size : (F ∪ S).card ≤ l+1) (sep : Disjoint F S) (inj : Set.InjOn τ (↑(F ∪ S) : Set E)) :
    ((1 - (4*η + 3*B)) ^ S.card * ∏ x ∈ S, P x (τ x)) *
        (matching r.toStochastic).pr (Frozen F τ) ≤
      (matching r.toStochastic).pr (Frozen (F ∪ S) τ) ∧
    (matching r.toStochastic).pr (Frozen (F ∪ S) τ) ≤
      ((1 + (4*η + 3*B)) ^ S.card * ∏ x ∈ S, P x (τ x)) *
        (matching r.toStochastic).pr (Frozen F τ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S ne ih =>
    have sep' := disjoint_insert_right.mp sep
    have out : x ∉ F ∪ S := fun he => (mem_union.mp he).elim sep'.1 ne
    rw [union_insert] at size inj ⊢
    rw [card_insert_of_notMem out] at size
    have short : (F ∪ S).card ≤ l := by omega
    have ext : ∀ i ∈ F ∪ S, τ i ≠ τ x := fun i hi eq =>
      out ((inj (mem_insert_of_mem hi) (mem_insert_self ..) eq) ▸ hi)
    obtain ⟨lo,up⟩ := edge_interval r t short out ext
    obtain ⟨lo',up'⟩ := ih (by omega) sep'.2 (inj.mono (subset_insert _ _))
    rw [card_insert_of_notMem ne,prod_insert ne,pow_succ,pow_succ]
    have a := mul_nonneg (sub_nonneg.mpr small) (r.nn x (τ x))
    have b : 0 ≤ (1 + (4*η + 3*B)) * P x (τ x) :=
      mul_nonneg (by linarith [t.nn,r.bound]) (r.nn _ _)
    constructor
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left lo' a).trans lo)
      exact le_of_eq (by ring)
    · refine (up.trans (mul_le_mul_of_nonneg_left up' b)).trans_eq ?_
      ring

theorem joint_upper (r : Regular P B J) (t : Band B J η l d) (small : 4*η + 3*B ≤ 1)
    (size : (F ∪ S).card ≤ l+1) (sep : Disjoint F S) (τ : E → Y) :
    (matching r.toStochastic).pr (Frozen (F ∪ S) τ) ≤
      (2*B)^S.card * (matching r.toStochastic).pr (Frozen F τ) := by
  have non := (matching r.toStochastic).pr_nn (Frozen F τ)
  have nn := r.bound
  by_cases inj : Set.InjOn τ (↑(F ∪ S) : Set E)
  · refine (joint_edges r t small size sep inj).2.trans (mul_le_mul_of_nonneg_right ?_ non)
    rw [mul_pow]
    apply mul_le_mul _ _ (prod_nonneg (fun _ _ => r.nn _ _)) (by positivity)
    · exact pow_le_pow_left₀ (by linarith [t.nn]) (by linarith) _
    · rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => r.nn _ _) (fun _ _ => r.entry _ _)
  · have none (M : E ≃ Y) : ¬ Frozen (F ∪ S) τ M := by
      intro ok
      exact inj (fun i hi j hj eq => M.injective ((ok _ hi).trans (eq.trans (ok _ hj).symm)))
    simp only [Law.pr,bit_no (none _),Law.mean_const]
    exact mul_nonneg (by positivity) non

theorem frozen_positive (r : Regular P B J) (t : Band B J η l d) (small : 4*η + 3*B < 1)
    (size : S.card ≤ l+1) (inj : Set.InjOn τ (S : Set E))
    (pos : ∀ i ∈ S, 0 < P i (τ i)) :
    0 < (matching r.toStochastic).pr (Frozen S τ) := by
  have win := (joint_edges r t small.le (F := ∅) (S := S)
    (by simpa using size) (disjoint_empty_left _) (τ := τ) (by simpa using inj)).1
  have one : (matching r.toStochastic).pr (Frozen ∅ τ) = 1 := by
    simp [Law.pr,Frozen]
  rw [one,mul_one,empty_union] at win
  exact lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.mpr small) _) (prod_pos pos)) win

end RotaPacking.Walk
