module

public import RotaRectangular.Allocation
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith

/-!
# Closed profiles of a loopless finite matroid

The same threshold lift handles closure and the largest minimizer defining
the center. Monotonicity of the set map gives continuity in the uniform norm.
-/

@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaRectangular

variable {E : Type*} [DecidableEq E] [Fintype E]
variable {ρ : Finset E → ℕ} (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)

def cl (ρ : Finset E → ℕ) (S : Finset E) := univ.filter (fun e => ρ (insert e S) = ρ S)

@[simp] theorem mem_cl {S : Finset E} {e : E} : e ∈ cl ρ S ↔ ρ (insert e S) = ρ S := by
  simp [cl]

theorem cl_contains (ρ : Finset E → ℕ) (S : Finset E) : S ⊆ cl ρ S :=
  fun e he => mem_cl.mpr (by rw [insert_eq_of_mem he])

include hl

theorem cl_mono : Monotone (cl ρ) := by
  intro S T h e he
  apply mem_cl.mpr
  have hsub := hl.sub (insert e S) T
  rw [mem_cl.mp he, insert_union, union_eq_right.mpr h] at hsub
  have h' : ρ S ≤ ρ (insert e S ∩ T) := hl.mono (subset_inter (subset_insert _ _) h)
  have := hl.mono (subset_insert e T)
  omega

theorem cl_rank (S : Finset E) : ρ (cl ρ S) = ρ S := by
  suffices ∀ T ⊆ cl ρ S, ρ (T ∪ S) = ρ S by
    simpa only [union_eq_left.mpr (cl_contains ρ S)] using this (cl ρ S) Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T _ ih =>
    intro h
    obtain ⟨ha,hT⟩ := insert_subset_iff.mp h
    rw [insert_union, mem_cl.mp (cl_mono hl (subset_union_right (s₁ := T)) ha), ih hT]

theorem cl_idem (S : Finset E) : cl ρ (cl ρ S) = cl ρ S := by
  refine Subset.antisymm ?_ (cl_contains _ _)
  intro e he
  apply mem_cl.mpr
  exact le_antisymm ((hl.mono (insert_subset_insert e (cl_contains ρ S))).trans
    ((mem_cl.mp he).trans (cl_rank hl S)).le) (hl.mono (subset_insert _ _))

theorem cl_empty (h : ∀ e, ρ {e} = 1) : cl ρ ∅ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have h' := mem_cl.mp hx
  have := hl.bound ∅
  simp [h] at h' this
  omega

omit hl

def cut (x : E → ℝ) (t : ℝ) := univ.filter fun e => t ≤ x e
def above (x : E → ℝ) (t : ℝ) := univ.filter fun e => t < x e
def levels (x : E → ℝ) := (univ.image x).filter (0 < ·)
def FlatProfile (ρ : Finset E → ℕ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ t, 0 < t → cl ρ (cut x t) = cut x t

omit [DecidableEq E] in
@[simp] theorem mem_cut {x : E → ℝ} {t : ℝ} {e : E} : e ∈ cut x t ↔ t ≤ x e := by simp [cut]
omit [DecidableEq E] in
@[simp] theorem mem_above {x : E → ℝ} {t : ℝ} {e : E} : e ∈ above x t ↔ t < x e := by simp [above]
omit [DecidableEq E] in
@[simp] theorem mem_levels {x : E → ℝ} {t : ℝ} :
    t ∈ levels x ↔ 0 < t ∧ ∃ e, x e = t := by simp [levels,and_comm]

omit [DecidableEq E] in
theorem cut_anti (x : E → ℝ) : Antitone (cut x) :=
  fun _ _ h _ he => mem_cut.mpr (h.trans (mem_cut.mp he))

omit [DecidableEq E] in
theorem above_eq_cut {x : E → ℝ} {t : ℝ} (h : (above x t).Nonempty) :
    ∃ u > t, above x t = cut x u := by
  obtain ⟨e,he,hle⟩ := exists_min_image _ x h
  refine ⟨_,mem_above.mp he,?_⟩
  exact Subset.antisymm (fun i hi => mem_cut.mpr (hle i hi))
    (fun i hi => mem_above.mpr ((mem_above.mp he).trans_le (mem_cut.mp hi)))

theorem above_flat (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1)
    {x : E → ℝ} (hx : FlatProfile ρ x) {t : ℝ} (ht : 0 ≤ t) :
    cl ρ (above x t) = above x t := by
  by_cases h : (above x t).Nonempty
  · obtain ⟨u,hu,r⟩ := above_eq_cut h
    rw [r]; exact hx.2 _ (ht.trans_lt hu)
  simp [not_nonempty_iff_eq_empty.mp h, cl_empty hl h0]

theorem card_levels (hl : RankLaw ρ) (h0 : ∀ e, ρ {e} = 1) {x : E → ℝ} (hx : FlatProfile ρ x) :
    (levels x).card ≤ ρ univ := by
  let r := fun t => ρ (cut x t)
  have h (u v : ℝ) (hu : u ∈ levels x) (hv : v ∈ levels x) (hlt : u < v) :
      r v < r u := by
    obtain ⟨_,e,rfl⟩ := mem_levels.mp hu
    have hne : e ∉ cl ρ (cut x v) := by
      rw [hx.2 _ (mem_levels.mp hv).1, mem_cut]
      exact hlt.not_ge
    have hmem := (mem_cut (x := x) (e := e)).mpr le_rfl
    exact lt_of_lt_of_le ((hl.mono (subset_insert e (cut x v))).lt_of_ne
      (Ne.symm (mt mem_cl.mpr hne))) (hl.mono (insert_subset hmem (cut_anti x hlt.le)))
  have hi : Set.InjOn r (levels x) := by
    intro u hu v hv heq
    rcases lt_trichotomy u v with l|l|l
    · exact False.elim ((h u v hu hv l).ne heq.symm)
    · exact l
    · exact False.elim ((h v u hv hu l).ne heq)
  rw [← card_image_iff.mpr hi]
  have hsub : (levels x).image r ⊆ Icc 1 (ρ univ) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,e,rfl⟩ := mem_levels.mp hu
    have h' : 1 ≤ ρ (cut x (x e)) := by
      rw [← h0 e]
      exact hl.mono (singleton_subset_iff.mpr (mem_cut.mpr le_rfl))
    exact mem_Icc.mpr ⟨h',hl.mono (subset_univ _)⟩
  simpa using card_le_card hsub


def liftProfile (φ : Finset E → Finset E) (x : E → ℝ) (e : E) : ℝ :=
  (insert 0 ((levels x).filter fun t => e ∈ φ (cut x t))).max' ⟨0, mem_insert_self ..⟩

theorem lift_nonneg (φ : Finset E → Finset E) (x : E → ℝ) (e : E) :
    0 ≤ liftProfile φ x e := le_max' _ _ (mem_insert_self ..)

theorem lift_cut {φ : Finset E → Finset E} (hφ : Monotone φ) (hemp : φ ∅ = ∅)
    (x : E → ℝ) {t : ℝ} (ht : 0 < t) : cut (liftProfile φ x) t = φ (cut x t) := by
  ext e
  rw [mem_cut]
  constructor
  · intro h
    have hmem : liftProfile φ x e ∈ insert 0 ((levels x).filter fun u => e ∈ φ (cut x u)) :=
      max'_mem _ _
    rcases mem_insert.mp hmem with hzero|he
    · exact False.elim ((ht.trans_le h).ne' hzero)
    exact hφ (cut_anti x h) (mem_filter.mp he).2
  · intro h
    have hne : (cut x t).Nonempty := by
      by_contra! hempty
      simp [hempty,hemp] at h
    obtain ⟨i,hi,hmin⟩ := exists_min_image _ x hne
    have hle := mem_cut.mp hi
    have hsub : cut x t ⊆ cut x (x i) := fun j hj => mem_cut.mpr (hmin j hj)
    exact hle.trans (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_levels.mpr ⟨ht.trans_le hle,i,rfl⟩,hφ hsub h⟩)))

theorem lift_le {φ : Finset E → Finset E} (hφ : Monotone φ) (hemp : φ ∅ = ∅)
    {x y : E → ℝ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, x i ≤ y i + d) (e : E) :
    liftProfile φ x e ≤ liftProfile φ y e + d := by
  by_contra! hn
  have hpos := lift_nonneg φ y e
  have ht : 0 < liftProfile φ x e := by linarith
  have hu : 0 < liftProfile φ x e - d := by linarith
  have hleft : e ∈ φ (cut x (liftProfile φ x e)) := by
    rw [← lift_cut hφ hemp _ ht,mem_cut]
  have hsub : cut x (liftProfile φ x e) ⊆ cut y (liftProfile φ x e - d) := by
    intro i hi; rw [mem_cut] at *
    linarith [h i]
  have hr := hφ hsub hleft
  rw [← lift_cut hφ hemp _ hu,mem_cut] at hr
  linarith

theorem lift_continuous {φ : Finset E → Finset E} (hφ : Monotone φ) (hemp : φ ∅ = ∅) :
    Continuous (liftProfile φ) := by
  refine Metric.continuous_iff.mpr ?_
  intro x ε hε
  refine ⟨ε,hε,fun y hy => ?_⟩
  apply lt_of_le_of_lt _ hy
  refine (dist_pi_le_iff dist_nonneg).mpr ?_
  intro e
  rw [Real.dist_eq,abs_le]
  have h (i : E) := dist_le_pi_dist y x i
  simp only [Real.dist_eq,abs_le] at h
  have h1 := lift_le hφ hemp (x := y) (y := x) (d := dist y x) dist_nonneg
    (fun i => by linarith [h i]) e
  have h2 := lift_le hφ hemp (x := x) (y := y) (d := dist y x) dist_nonneg
    (fun i => by linarith [h i]) e
  constructor <;> linarith

def closeProfile (ρ : Finset E → ℕ) := liftProfile (cl ρ)

include hl h0

theorem close_cut (x : E → ℝ) {t : ℝ} (ht : 0 < t) :
    cut (closeProfile ρ x) t = cl ρ (cut x t) :=
  lift_cut (cl_mono hl) (cl_empty hl h0) x ht

theorem close_flat (x : E → ℝ) : FlatProfile ρ (closeProfile ρ x) := by
  refine ⟨lift_nonneg _ x, fun t ht => ?_⟩
  rw [close_cut hl h0 x ht,cl_idem hl]

theorem close_continuous : Continuous (closeProfile ρ) :=
  lift_continuous (cl_mono hl) (cl_empty hl h0)

theorem close_ge (x : E → ℝ) (e : E) : x e ≤ closeProfile ρ x e := by
  by_cases h : 0 < x e
  · rw [← mem_cut,close_cut hl h0 x h]
    exact cl_contains _ _ (mem_cut.mpr le_rfl)
  exact (le_of_not_gt h).trans (lift_nonneg _ _ _)

theorem close_id {x : E → ℝ} (hx : FlatProfile ρ x) : closeProfile ρ x = x := by
  ext e
  apply le_antisymm _ (close_ge hl h0 x e)
  by_contra! h
  have hmem : e ∈ cut (closeProfile ρ x) (closeProfile ρ x e) := mem_cut.mpr le_rfl
  have hpos := lt_of_le_of_lt (hx.1 e) h
  rw [close_cut hl h0 x hpos,hx.2 _ hpos,mem_cut] at hmem
  exact h.not_ge hmem

def shift (x c : E → ℝ) (s : ℝ) (e : E) := max (x e - s) (min (c e) (x e + s))
def compress (ρ : Finset E → ℕ) (x c : E → ℝ) (s : ℝ) := closeProfile ρ (shift x c s)

theorem compress_lipschitz (x c : E → ℝ) (s t : ℝ) (e : E) :
    |compress ρ x c s e - compress ρ x c t e| ≤ |s - t| := by
  have step (u v : ℝ) (h : |u-v| ≤ |s-t|) :
      compress ρ x c u e ≤ compress ρ x c v e + |s-t| := by
    refine lift_le (cl_mono hl) (cl_empty hl h0) (abs_nonneg _) ?_ e
    intro i
    have hh := abs_le.mp h
    have := abs_nonneg (s-t)
    unfold shift
    simp only [max_def,min_def]
    split_ifs <;> linarith
  have h₁ := step s t le_rfl
  have h₂ := step t s (abs_sub_comm t s).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem compress_close {x : E → ℝ} (hx : FlatProfile ρ x) (c : E → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (e : E) : |compress ρ x c s e - x e| ≤ s := by
  have he : shift x c 0 = x := by ext i; simp [shift]
  simpa [compress,he,close_id hl h0 hx,abs_of_nonneg hs] using compress_lipschitz hl h0 x c s 0 e

theorem compress_continuous {P : Type*} [TopologicalSpace P]
    {x c : P → E → ℝ} {s : P → ℝ}
    (hx : Continuous x) (hc : Continuous c) (hs : Continuous s) :
    Continuous (fun p => compress ρ (x p) (c p) (s p)) := by
  apply (close_continuous hl h0).comp
  refine continuous_pi fun i => ?_
  have hx' := (continuous_apply i).comp hx
  exact (hx'.sub hs).max (((continuous_apply i).comp hc).min (hx'.add hs))


omit hl h0

/-- Objective at a threshold, with the additive constant removed. -/
def cost (ρ : Finset E → ℕ) (m : ℕ) (U S : Finset E) : ℝ :=
  (m : ℝ) * ρ S - 2 * ((S ∩ U).card : ℝ)

def largest (ρ : Finset E → ℕ) (m : ℕ) (U S : Finset E) : Prop :=
  (∀ T, cost ρ m U S ≤ cost ρ m U T) ∧
    (∀ T, cost ρ m U T ≤ cost ρ m U S → T.card ≤ S.card)

theorem largest_exists (ρ : Finset E → ℕ) (m : ℕ) (U : Finset E) :
    ∃ S, largest ρ m U S := by
  classical
  obtain ⟨S,_,hS⟩ := exists_min_image univ (cost ρ m U) univ_nonempty
  let D := univ.filter fun T => cost ρ m U T ≤ cost ρ m U S
  obtain ⟨T,hT,hmax⟩ := exists_max_image D Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have ht := (mem_filter.mp hT).2
  exact ⟨T,fun B => ht.trans (hS B (mem_univ _)),
    fun B hb => hmax B (mem_filter.mpr ⟨mem_univ _,hb.trans ht⟩)⟩

def chooseCenter (ρ : Finset E → ℕ) (m : ℕ) (U : Finset E) :=
  Classical.choose (largest_exists ρ m U)

theorem center_spec (ρ : Finset E → ℕ) (m : ℕ) (U : Finset E) :
    largest ρ m U (chooseCenter ρ m U) := Classical.choose_spec (largest_exists ρ m U)

include hl

theorem chooseCenter_mono (m : ℕ) : Monotone (chooseCenter ρ m) := by
  intro U V h
  let S := chooseCenter ρ m U
  let T := chooseCenter ρ m V
  have sub : cost ρ m U (S ∩ T) + cost ρ m V (S ∪ T) ≤
      cost ρ m U S + cost ρ m V T := by
    have hcard : (S ∩ U).card + (T ∩ V).card ≤
        (S ∩ T ∩ U).card + ((S ∪ T) ∩ V).card := by
      rw [← card_union_add_card_inter,add_comm]
      apply Nat.add_le_add <;> apply card_le_card
      · intro e he
        simp only [mem_inter] at *
        exact ⟨⟨he.1.1,he.2.1⟩,he.1.2⟩
      · intro e he
        simp only [mem_inter,mem_union] at *
        exact he.elim (fun he => ⟨Or.inl he.1,h he.2⟩) (fun he => ⟨Or.inr he.1,he.2⟩)
    have hr : (ρ (S ∩ T) : ℝ) + ρ (S ∪ T) ≤ (ρ S : ℝ) + ρ T := by
      exact_mod_cast hl.sub S T
    have hc := Nat.cast_le (α := ℝ) |>.mpr hcard
    simp only [Nat.cast_add] at hc
    unfold cost
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)]
  have hmin : cost ρ m U S ≤ cost ρ m U (S ∩ T) := (center_spec ρ m U).1 _
  have hsize : (S ∪ T).card ≤ T.card := (center_spec ρ m V).2 _ (by
    change cost ρ m V (S ∪ T) ≤ cost ρ m V T
    linarith)
  change S ⊆ T
  exact union_eq_right.mp (eq_of_subset_of_card_le subset_union_right hsize).symm

theorem chooseCenter_closed (m : ℕ) (U : Finset E) :
    cl ρ (chooseCenter ρ m U) = chooseCenter ρ m U := by
  let S := chooseCenter ρ m U
  have h : (S ∩ U).card ≤ (cl ρ S ∩ U).card :=
    card_le_card (inter_subset_inter_right (cl_contains ρ S))
  apply Eq.symm
  apply eq_of_subset_of_card_le (cl_contains _ _)
  apply (center_spec ρ m U).2
  change cost ρ m U (cl ρ S) ≤ cost ρ m U S
  unfold cost
  rw [cl_rank hl]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) _

include h0

theorem chooseCenter_empty {m : ℕ} (hm : 0 < m) : chooseCenter ρ m ∅ = ∅ := by
  let S : Finset E := chooseCenter ρ m ∅
  have h : cost ρ m ∅ S ≤ cost ρ m ∅ ∅ := (center_spec ρ m ∅).1 _
  have hρ : ρ ∅ = 0 := Nat.eq_zero_of_le_zero (hl.bound _)
  simp [cost,hρ] at h
  apply eq_empty_of_forall_notMem
  intro e he
  have hpos : 0 < ρ S := lt_of_lt_of_le (show 0 < ρ {e} by rw [h0]; decide) (hl.mono (singleton_subset_iff.mpr he))
  exact (mul_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) (Nat.cast_pos.mpr hpos)).not_ge h

def center (ρ : Finset E → ℕ) (m : ℕ) := liftProfile (chooseCenter ρ m)

theorem center_cut {m : ℕ} (hm : 0 < m) (u : E → ℝ) {t : ℝ} (ht : 0 < t) :
    cut (center ρ m u) t = chooseCenter ρ m (cut u t) :=
  lift_cut (chooseCenter_mono hl m) (chooseCenter_empty hl h0 hm) u ht

theorem center_flat {m : ℕ} (hm : 0 < m) (u : E → ℝ) : FlatProfile ρ (center ρ m u) := by
  refine ⟨lift_nonneg _ _, fun t ht => ?_⟩
  rw [center_cut hl h0 hm u ht,chooseCenter_closed hl]

theorem center_continuous {m : ℕ} (hm : 0 < m) : Continuous (center ρ m) :=
  lift_continuous (chooseCenter_mono hl m) (chooseCenter_empty hl h0 hm)

theorem centerOptimal {m : ℕ} (hm : 0 < m) (u : E → ℝ) {t : ℝ} (ht : 0 < t)
    (S : Finset E) :
    (m : ℝ) * ρ (cut (center ρ m u) t) - 2 * ((cut (center ρ m u) t ∩ cut u t).card : ℝ)
      ≤ (m : ℝ) * ρ S - 2 * ((S ∩ cut u t).card : ℝ) := by
  rw [center_cut hl h0 hm u ht]
  exact (center_spec ρ m (cut u t)).1 S

end RotaRectangular
