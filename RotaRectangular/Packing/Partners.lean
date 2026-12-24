module

public import RotaRectangular.Packing.Dummy

/-! Conditioning on earlier dummy partners is a finite disintegration into
frozen edges. The inequality holds even on a prefix of probability zero. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d l : ℕ} {B J η : ℝ} {F D : Finset E} {τ : E → Y}
  {S : Finset Y} {f : (E ≃ Y) → ℝ} {z y : Y} {x : E}

def observed (D F : Finset E) (τ : E → Y) (S : Finset Y) (M : E ≃ Y) :=
  Frozen F τ M ∧ S ⊆ partners D M

omit [Fintype E] [Fintype Y] [DecidableEq E] in
theorem mem_partners (D : Finset E) (M : E ≃ Y) (y : Y) :
    y ∈ partners D M ↔ M.symm y ∈ D := by
  simp [partners,← Equiv.eq_symm_apply]

omit [Fintype E] [Fintype Y] [DecidableEq Y] in
theorem extend_frozen (out : x ∉ F) (τ : E → Y) (z : Y) (M : E ≃ Y) :
    Frozen (insert x F) (Function.update τ x z) M ↔ Frozen F τ M ∧ M x = z := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,by simpa using h x (mem_insert_self ..)⟩
    have ne : i ≠ x := by rintro rfl; contradiction
    simpa [ne] using h i (mem_insert_of_mem hi)
  · rintro ⟨h,eq⟩ i hi
    rcases mem_insert.mp hi with rfl | hi
    · simpa using eq
    · have ne : i ≠ x := by rintro rfl; contradiction
      simpa [ne] using h i hi

omit [Fintype E] [Fintype Y] in
theorem exclude_partner (ne : z ∉ S) (M : E ≃ Y) (eq : M x = z) :
    S ⊆ partners (D.erase x) M ↔ S ⊆ partners D M := by
  constructor
  · exact fun h => h.trans (image_mono M (erase_subset ..))
  · intro h w hw
    rw [mem_partners,mem_erase]
    refine ⟨?_,(mem_partners D M w).mp (h hw)⟩
    intro e
    have ew : w = z := (M.apply_symm_apply w).symm.trans ((congrArg M e).trans eq)
    exact ne (ew ▸ hw)

theorem observed_split (P : Matrix E Y ℝ) (f : (E ≃ Y) → ℝ)
    (sep : Disjoint D F) (τ : E → Y) (ne : z ∉ S) :
    part P f (observed D F τ (insert z S)) =
      ∑ x ∈ D, part P f (observed (D.erase x) (insert x F) (Function.update τ x z) S) := by
  unfold part
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  have facts (x : E) (hx : x ∈ D) :
      observed (D.erase x) (insert x F) (Function.update τ x z) S M ↔
        M.symm z = x ∧ Frozen F τ M ∧ S ⊆ partners D M := by
    unfold observed
    rw [extend_frozen (disjoint_left.mp sep hx)]
    by_cases he : M x = z
    · rw [exclude_partner ne M he]
      simp [← he]
    · have bad : M.symm z ≠ x := fun h => he (by rw [← h,M.apply_symm_apply])
      simp [bad,he]
  by_cases hz : M.symm z ∈ D
  · rw [sum_eq_single_of_mem (M.symm z) hz]
    · rw [propext (facts _ hz)]
      simp [observed,insert_subset_iff,mem_partners,hz]
    · intro x hx h
      rw [bit_no (mt (facts x hx).mp (fun he => h he.1.symm)),mul_zero,zero_mul]
  · rw [sum_eq_zero]
    · simp [observed,insert_subset_iff,mem_partners,hz]
    · intro x hx
      have bad := mt (facts x hx).mp (fun he => hz (he.1.symm ▸ hx))
      rw [bit_no bad,mul_zero,zero_mul]

theorem one_partner (r : Regular P B J) (a : Band B J η l d)
    (pos : ∀ M, 0 ≤ f M) (tilt : ∀ (M : E ≃ Y) (x : E) (p : Fin (d+1) → E),
      f (switch x p M) ≤ 3 * f M) (size : F.card ≤ l) (sep : Disjoint D F)
    (τ : E → Y) (y : Y) :
    part P f (observed D F τ {y}) ≤
      9 * (∑ x ∈ D, P x y) * part P f (Frozen F τ) := by
  rw [← insert_empty_eq y,observed_split P f sep τ (notMem_empty _),mul_sum,sum_mul]
  refine sum_le_sum fun x hx => ?_
  have free := disjoint_left.mp sep hx
  have eq : observed (D.erase x) (insert x F) (Function.update τ x y) ∅ =
      present F τ x y := by
    funext M
    exact propext (by simp [observed,extend_frozen free,present])
  rw [eq]
  have nn := part_nn r.nn pos (Frozen F τ)
  have pn := r.nn x y
  by_cases outside : ∀ i ∈ F, τ i ≠ y
  · have tilted : Tilt F τ x y d f 0 3 := by
      intro M p _
      exact ⟨by simpa using pos (switch x p M),tilt M x p⟩
    have hi := (edge_odds r a size free outside pos (by norm_num) (by norm_num) tilted).2
    have yes := part_nn r.nn pos (present F τ x y)
    have no := part_nn r.nn pos (absent F τ x y)
    rw [split_part _ _ F τ x y]
    exact hi.trans (by linarith [mul_nonneg pn yes,
      mul_le_mul_of_nonneg_right a.small (mul_nonneg pn no)])
  · have none (M : E ≃ Y) : ¬ present F τ x y M := by
      rintro ⟨h,he⟩
      apply outside
      intro i hi eq
      exact free ((M.injective ((h _ hi).trans (eq.trans he.symm))) ▸ hi)
    have zero : part P f (present F τ x y) = 0 := by simp [part,bit_no (none _)]
    rw [zero]
    positivity

theorem partner_cap (r : Regular P B J) (a : Band B J η l d)
    (pos : ∀ M, 0 ≤ f M) (tilt : ∀ (M : E ≃ Y) (x : E) (p : Fin (d+1) → E),
      f (switch x p M) ≤ 3 * f M) (size : F.card + S.card ≤ l) (sep : Disjoint D F)
    (τ : E → Y) (fresh : y ∉ S) :
    part P f (observed D F τ (insert y S)) ≤
      9 * (∑ x ∈ D, P x y) * part P f (observed D F τ S) := by
  induction S using Finset.induction_on generalizing F D τ with
  | empty =>
    have eq : observed D F τ ∅ = Frozen F τ := by funext M; simp [observed]
    rw [eq]
    exact one_partner r a pos tilt (by simpa using size) sep τ y
  | @insert z S ne ih =>
    have yz := not_or.mp (mt mem_insert.mpr fresh)
    rw [insert_comm y z,observed_split P f sep τ (show z ∉ insert y S by
      simp [Ne.symm yz.1,ne]),observed_split P f sep τ ne,mul_sum]
    refine sum_le_sum fun x hx => ?_
    have free := disjoint_left.mp sep hx
    have sep' : Disjoint (D.erase x) (insert x F) := by
      exact disjoint_insert_right.mpr ⟨notMem_erase _ _,sep.mono_left (erase_subset ..)⟩
    have size' : (insert x F).card + S.card ≤ l := by
      rw [card_insert_of_notMem free]
      rw [card_insert_of_notMem ne] at size
      omega
    refine (ih size' sep' (Function.update τ x z) yz.2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun i _ _ => r.nn i y))
      (by norm_num)) (part_nn r.nn pos _)

end RotaPacking.Walk
