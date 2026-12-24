module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section

open Finset

namespace RotaRectangular

/-! Two finite parts of the proof. The superlevel count is supplied by the
algebraic-independence argument in the paper. Its consequence for sums is
proved here using Hall's theorem, without invoking integration. -/

/-- If every positive level has at least as many available parameters as
active cells, then each positive cell gets its own sufficiently large charge.
The index type I consists of just the positive cells. -/
theorem chargeInjection {I J : Type*} [Fintype I] [Fintype J]
    (s : I → ℝ) (c : J → ℝ) (hs : ∀ i, 0 < s i)
    (count : ∀ a : ℝ, 0 ≤ a →
      (univ.filter fun i => a < s i).card ≤ (univ.filter fun j => a < c j).card) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i, s i ≤ c (f i) := by
  classical
  let A (i : I) := univ.filter fun j => s i ≤ c j
  have hall : ∀ t : Finset I, t.card ≤ (t.biUnion A).card := by
    intro t
    by_cases ne : t.Nonempty
    · obtain ⟨i, hi, hmin⟩ := exists_min_image t s ne
      let small := insert (0 : ℝ) ((univ.image c).filter fun z => z < s i)
      obtain ⟨a, ha, hmax⟩ := exists_max_image small id ⟨0, mem_insert_self ..⟩
      have ha0 : 0 ≤ a := hmax 0 (mem_insert_self ..)
      have hai : a < s i := by
        rcases mem_insert.mp ha with ha | ha
        · rw [ha]; exact hs i
        · exact (mem_filter.mp ha).2
      have l : t ⊆ univ.filter fun k => a < s k :=
        fun k hk => mem_filter.mpr ⟨mem_univ _, hai.trans_le (hmin k hk)⟩
      have r : (univ.filter fun j => a < c j) ⊆ t.biUnion A := by
        intro j hj
        refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        by_contra! h
        have hmem : c j ∈ small := mem_insert_of_mem
          (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), h⟩)
        exact (not_lt_of_ge (show c j ≤ a from hmax _ hmem)) (mem_filter.mp hj).2
      exact (card_le_card l).trans ((count a ha0).trans (card_le_card r))
    · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨f, hinj, hA⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, hinj, fun i => (mem_filter.mp (hA i)).2⟩

/-- Summing the charged cells costs at most the parameter budget. -/
theorem totalCharge {I J : Type*} [Fintype I] [Fintype J]
    (s : I → ℝ) (c : J → ℝ) (hs : ∀ i, 0 < s i) (hc : ∀ j, 0 ≤ c j)
    (count : ∀ a : ℝ, 0 ≤ a →
      (univ.filter fun i => a < s i).card ≤ (univ.filter fun j => a < c j).card) :
    ∑ i, s i ≤ ∑ j, c j := by
  classical
  obtain ⟨f, hinj, hle⟩ := chargeInjection s c hs count
  calc
    _ ≤ ∑ i, c (f i) := sum_le_sum fun i _ => hle i
    _ = ∑ j ∈ univ.image f, c j := (sum_image hinj.injOn).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg hc

/-- Given the scale, center and maximum bounds from the manuscript,
simultaneous ties forcing the stated threshold counts are impossible.
The center budget is kept separate from the r global charges. -/
theorem noTotalTie {I J : Type*} [Fintype I] [Fintype J]
    (s : I → ℝ) (c : J → ℝ) (hs : ∀ i, 0 < s i) (hc : ∀ j, 0 ≤ c j)
    {r m L H S : ℝ} (hr : 0 < r) (width : 36*r ≤ m) (hL : 0 < L)
    (low : L ≤ 5 * ∑ i, s i) (budget : ∑ j, c j ≤ H + r*S)
    (center : m*H < 6*r*L) (scale : 35*m*S ≤ 37*L) :
    ¬ (∀ a : ℝ, 0 ≤ a →
      (univ.filter fun i => a < s i).card ≤ (univ.filter fun j => a < c j).card) := by
  intro tie
  have hm : 0 < m := by linarith
  have high := (totalCharge s c hs hc tie).trans budget
  have h₁ := mul_le_mul_of_nonneg_left (low.trans (mul_le_mul_of_nonneg_left high
    (by norm_num : (0:ℝ) ≤ 5))) hm.le
  have h₂ := mul_le_mul_of_nonneg_left scale hr.le
  have h₃ := mul_le_mul_of_nonneg_right width hL.le
  nlinarith only [h₁, h₂, h₃, center, mul_pos hr hL]

/-- The winner rule in one cell cannot select two
different positive winners for the same input row and output column. -/
theorem uniqueWinner {E : Type*} (score : E → ℝ) {e f : E}
    (he : ∀ g, g ≠ e → score g < score e)
    (hf : ∀ g, g ≠ f → score g < score f) : e = f := by
  by_contra h
  exact (he f (Ne.symm h)).asymm (hf e h)

/-- The test formulation implies the rank inequality for every subset
of occurrences by testing the closures of the allowed parts. -/
theorem permissionRank {E J : Type*} [DecidableEq E] [Fintype J]
    (P : J → Finset E) (rank : Finset E → ℕ) (cl : Finset E → Finset E)
    (contains : ∀ A, A ⊆ cl A) (sameRank : ∀ A, rank (cl A) = rank A)
    (closed : ∀ A, cl (cl A) = cl A)
    (hit : ∀ (U : Finset E) (F : J → Finset E), (∀ j, cl (F j) = F j) →
      ∑ j, rank (F j) < U.card → ∃ j, ∃ e ∈ P j, e ∈ U ∧ e ∉ F j)
    (U : Finset E) : U.card ≤ ∑ j, rank (U ∩ P j) := by
  by_contra! h
  obtain ⟨j,e,he,hu,out⟩ := hit U (fun j => cl (U ∩ P j)) (fun _ => closed _)
    (by simpa only [sameRank] using h)
  exact out (contains _ (mem_inter.mpr ⟨hu,he⟩))

/-- An empty-cell pattern of positive regular degree contains a perfect
matching. The two parts can be arbitrary finite types of equal size. -/
theorem regularMatching {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : X → Finset Y) (size : Fintype.card X = Fintype.card Y)
    {d : ℕ} (hd : 0 < d) (row : ∀ x, (A x).card = d)
    (col : ∀ y, (univ.filter fun x => y ∈ A x).card = d) :
    ∃ f : X ≃ Y, ∀ x, f x ∈ A x := by
  classical
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion A).card := by
    intro s
    let t := s.biUnion A
    have eq (x : X) (hx : x ∈ s) : ∑ y ∈ t, (if y ∈ A x then 1 else 0 : ℕ) = d := by
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr, row]
      exact fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
    have le (y : Y) : ∑ x ∈ s, (if y ∈ A x then 1 else 0 : ℕ) ≤ d := by
      rw [← card_filter, ← col y]
      exact card_le_card (filter_subset_filter _ (subset_univ s))
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      s.card*d = ∑ _x ∈ s, d := by simp
      _ = ∑ x ∈ s, ∑ y ∈ t, (if y ∈ A x then 1 else 0 : ℕ) :=
        sum_congr rfl fun x hx => (eq x hx).symm
      _ = ∑ y ∈ t, ∑ x ∈ s, (if y ∈ A x then 1 else 0 : ℕ) := sum_comm
      _ ≤ ∑ _y ∈ t, d := sum_le_sum fun y _ => le y
      _ = _ := by simp [t]
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj,size⟩), hf⟩

/-- Fill a d-regular set of vacant cells by d common labels, each appearing
once in every row and every column. Each vacancy receives exactly one label. -/
theorem completeCommonCells {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : X → Finset Y) (size : Fintype.card X = Fintype.card Y)
    (d : ℕ) (row : ∀ x, (A x).card = d)
    (col : ∀ y, (univ.filter fun x => y ∈ A x).card = d) :
    ∃ F : Fin d → (X ≃ Y), (∀ i x, F i x ∈ A x) ∧
      ∀ x y, y ∈ A x → ∃! i, F i x = y := by
  classical
  induction d generalizing A with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro x y hy
    rw [card_eq_zero.mp (row x)] at hy
    simp at hy
  | succ d ih =>
    obtain ⟨f,hf⟩ := regularMatching A size (Nat.succ_pos d) row col
    let B (x : X) := (A x).erase (f x)
    have rb (x : X) : (B x).card = d := by
      simp [B, card_erase_of_mem (hf x), row x]
    have cb (y : Y) : (univ.filter fun x => y ∈ B x).card = d := by
      have eq : (univ.filter fun x => y ∈ B x) =
          (univ.filter fun x => y ∈ A x).erase (f.symm y) := by
        ext x
        simp only [B, mem_filter, mem_univ, true_and, mem_erase]
        rw [Ne, Ne, ← f.apply_eq_iff_eq, f.apply_symm_apply]
        simp only [eq_comm]
      have he : f.symm y ∈ (univ.filter fun x => y ∈ A x) :=
        mem_filter.mpr ⟨mem_univ _, by simpa using hf (f.symm y)⟩
      rw [eq, card_erase_of_mem he, col]
      rfl
    obtain ⟨F,hF,uniq⟩ := ih B rb cb
    refine ⟨Fin.cases f F, ?_, ?_⟩
    · intro i x
      cases i using Fin.cases with
      | zero => exact hf x
      | succ k => exact (mem_erase.mp (hF k x)).2
    · intro x y hy
      by_cases h : y = f x
      · subst y
        refine ⟨0, rfl, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ k => exact False.elim ((mem_erase.mp (hF k x)).1 hi)
      · obtain ⟨k, hk, only⟩ := uniq x y (mem_erase.mpr ⟨h,hy⟩)
        refine ⟨k.succ, hk, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => exact False.elim (h (Eq.symm hi))
        | succ j => exact congrArg Fin.succ (only j hi)

end RotaRectangular
