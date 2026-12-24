module

public import RotaRectangular.Subdivision
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The simplex lemma for simultaneous hits

Barycentric subdivision shrinks the mesh by at least a fixed factor. The
open-cover form of the simplex lemma follows from a Lebesgue number for
the support-restricted cover and the parity argument in `Subdivision.lean`.
-/

public section
noncomputable section
open Finset
namespace RotaRectangular

/-- A probability vector on the finite set of rank tests. -/
abbrev TestSimplex (A : Type*) [Fintype A] :=
  {p : A → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

namespace Subdivision

variable {A : Type*} [Fintype A]

theorem coord_le_one (p : TestSimplex A) (a : A) : p.val a ≤ 1 :=
  (single_le_sum (s := univ) (f := p.val) (fun y _ => p.property.1 y) (mem_univ a)).trans
    p.property.2.le

theorem compact_simplex (A : Type*) [Fintype A] : CompactSpace (TestSimplex A) := by
  refine (isCompact_iff_compactSpace (s := {p : A → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1})).mp ?_
  refine IsCompact.of_isClosed_subset (s := Set.Icc (0 : A → ℝ) 1) isCompact_Icc ?_ ?_
  · have hsum : Continuous (fun p : A → ℝ => ∑ i, p i) :=
      continuous_finsetSum _ (fun a _ => continuous_apply a)
    exact (isClosed_le continuous_const (continuous_id : Continuous (fun p : A → ℝ => p))).inter
      (isClosed_eq hsum continuous_const)
  · intro p hp
    exact ⟨hp.1, fun a => coord_le_one (A := A) ⟨p,hp⟩ a⟩

variable [DecidableEq A]

def vertex (a : A) : TestSimplex A :=
  ⟨fun i => if i = a then 1 else 0, fun i => by dsimp; split <;> simp, by simp⟩

theorem vertex_injective : Function.Injective (vertex (A := A)) := by
  intro a b hab
  have he := congrArg (fun p : TestSimplex A => p.val a) hab
  by_contra h
  simp [vertex,h] at he

variable [Nonempty A]

/-- The empty case is never used to cone a nonempty simplex. -/
def midpoint (s : Finset (TestSimplex A)) : TestSimplex A :=
  if h : s.Nonempty then
    ⟨fun i => (∑ x ∈ s, x.val i) / s.card,
      fun i => div_nonneg (sum_nonneg (fun x _ => x.property.1 i)) (Nat.cast_nonneg _),
      by
        dsimp only
        rw [← sum_div, sum_comm]
        simp only [fun (x : TestSimplex A) => x.property.2, sum_const, nsmul_eq_mul,
          mul_one, div_self (show (s.card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (card_pos.mpr h).ne')]⟩
  else vertex (Classical.arbitrary A)

theorem midpoint_apply (s : Finset (TestSimplex A)) (hs : s.Nonempty) (i : A) :
    (midpoint s).val i = (∑ x ∈ s, x.val i) / s.card := by
  simp [midpoint, hs]

def face (T : Finset A) (x : TestSimplex A) : Prop := ∀ a, 0 < x.val a → a ∈ T

theorem midpoint_face (T : Finset A) (s : Finset (TestSimplex A)) (hs : s.Nonempty)
    (h : ∀ x ∈ s, face T x) : face T (midpoint s) := by
  intro i hi
  by_contra hnot
  have he : ∑ x ∈ s, x.val i = 0 := sum_eq_zero fun x hx =>
    le_antisymm (le_of_not_gt fun hp => hnot (h x hx i hp)) (x.property.1 i)
  simp [midpoint_apply s hs i, he] at hi


theorem dist_mean_le (s : Finset (TestSimplex A)) (hs : s.Nonempty) (x : TestSimplex A)
    (d : ℝ) (hd : 0 ≤ d) (h : ∑ y ∈ s, dist y x ≤ s.card * d) :
    dist (midpoint s) x ≤ d := by
  change dist (midpoint s).val x.val ≤ d
  refine (dist_pi_le_iff hd).mpr ?_
  intro a
  rw [Real.dist_eq,midpoint_apply s hs]
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have eq : (∑ y ∈ s, y.val a) / s.card - x.val a =
      (∑ y ∈ s, (y.val a - x.val a)) / s.card := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hpos.ne']
  rw [eq,abs_div,abs_of_pos hpos, div_le_iff₀ hpos, mul_comm d]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans h)
  intro y _
  rw [← Real.dist_eq]
  exact dist_le_pi_dist y.val x.val a

theorem mean_ball (x : TestSimplex A) {d : ℝ} (hd : 0 ≤ d)
    (s : Finset (TestSimplex A)) (hs : s.Nonempty)
    (h : ∀ y ∈ s, dist y x ≤ d) : dist (midpoint s) x ≤ d := by
  apply dist_mean_le s hs x d hd
  simpa using sum_le_sum h

def ratio (A : Type*) [Fintype A] : ℝ := 1 - 1 / Fintype.card A

omit [DecidableEq A] in
theorem ratio_nonneg (A : Type*) [Fintype A] [Nonempty A] : 0 ≤ ratio A := by
  have h : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  exact sub_nonneg.mpr ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one h)).mpr (by simpa using h))

omit [DecidableEq A] in
theorem ratio_lt_one (A : Type*) [Fintype A] [Nonempty A] : ratio A < 1 :=
  sub_lt_self _ (div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos))

theorem shrink_vertex {s : Finset (TestSimplex A)} (hs : s.card ≤ Fintype.card A)
    {x : TestSimplex A} (hx : x ∈ s) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ y ∈ s, dist y x ≤ d) : dist (midpoint s) x ≤ ratio A * d := by
  classical
  refine dist_mean_le s ⟨x,hx⟩ x _ (mul_nonneg (ratio_nonneg A) hd) ?_
  have hpos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hq : (s.card : ℝ) / Fintype.card A ≤ 1 :=
    (div_le_iff₀ hpos).mpr (by rw [one_mul]; exact Nat.cast_le.mpr hs)
  have hc : ((s.erase x).card : ℝ) ≤ s.card * ratio A := by
    rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x,hx⟩), Nat.cast_one,
      ratio, mul_sub, mul_one, ← mul_div_assoc, mul_one]
    exact sub_le_sub_left hq _
  calc
    _ = ∑ y ∈ s.erase x, dist y x := by rw [← add_sum_erase s (fun y => dist y x) hx, dist_self, zero_add]
    _ ≤ ∑ _ ∈ s.erase x, d := sum_le_sum fun y hy => h y (mem_erase.mp hy).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc hd


open scoped Classical

/-- Nested faces have close barycenters because the largest face contains
each of its own vertices with weight at least 1 / |A|. -/
theorem shrink {s t : Finset (TestSimplex A)} (ht : Child midpoint s t)
    (hs : s.card ≤ Fintype.card A) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) :
    ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ratio A * d := by
  induction ht with
  | empty => simp
  | @step s t x hx prev _ ih =>
    have hd' := mul_nonneg (ratio_nonneg A) hd
    have hnear : ∀ y ∈ t, dist y (midpoint s) ≤ ratio A * d := by
      apply Child.forall_mem midpoint prev (p := fun y => dist y (midpoint s) ≤ ratio A * d)
        (mean_ball (midpoint s) hd')
      intro y hy
      have hy' := (mem_erase.mp hy).2
      rw [dist_comm]
      exact shrink_vertex hs hy' hd (fun z hz => h z hz y hy')
    have hsmall := ih ((card_le_card (erase_subset _ _)).trans hs)
      (fun y hy z hz => h y (mem_erase.mp hy).2 z (mem_erase.mp hz).2)
    intro y hy z hz
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hz with rfl|hz
      · simpa only [dist_self] using hd'
      · rw [dist_comm]; exact hnear z hz
    · rcases mem_insert.mp hz with rfl|hz
      · exact hnear y hy
      · exact hsmall y hy z hz

theorem witness {s : Finset (TestSimplex A)} {f : Cochain (TestSimplex A)}
    {n m : ℕ} (hs : s.card = m) (hm : m ≤ Fintype.card A)
    (h : repeatSub midpoint n m f s ≠ 0)
    {d : ℝ} (hd : 0 ≤ d) (mesh : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) :
    ∃ t, f t ≠ 0 ∧ ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ratio A ^ n * d := by
  induction n generalizing s d with
  | zero => exact ⟨s,h,by simpa only [pow_zero,one_mul] using mesh⟩
  | succ n ih =>
    have h' : repeatSub midpoint (n+1) m f s ≠ repeatSub midpoint (n+1) m 0 s := by
      rw [repeatSub_zero]; exact h
    rw [repeatSub, repeatSub] at h'
    obtain ⟨u,hu,hu'⟩ := distinguish midpoint hs h'
    rw [repeatSub_zero] at hu'
    rw [pow_succ,mul_assoc]
    exact ih ((Child.card midpoint hu).trans hs) hu'
      (mul_nonneg (ratio_nonneg A) hd) (shrink hu (hs.le.trans hm) hd mesh)

/-- Given any support-respecting coloring, find all colors in a set of
diameter at most the indicated power of the contraction factor. -/
theorem small_rainbow (c : TestSimplex A → A) (hc : ∀ x : TestSimplex A, 0 < x.val (c x)) (n : ℕ) :
    ∃ t : Finset (TestSimplex A), t.image c = univ ∧
      ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ratio A ^ n := by
  have hp := parity midpoint vertex vertex_injective c face
    (fun T a ha i hi => by
      by_cases h : i = a
      · exact h.symm ▸ ha
      · simp [vertex,h] at hi)
    midpoint_face (fun _ x hx => hx _ (hc x)) n univ
  have mesh : ∀ x ∈ univ.image (vertex (A := A)), ∀ y ∈ univ.image (vertex (A := A)),
      dist x y ≤ 1 := by
    intro x _ y _
    change dist x.val y.val ≤ 1
    refine (dist_pi_le_iff zero_le_one).mpr fun a => ?_
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [coord_le_one x a,coord_le_one y a,x.property.1 a,y.property.1 a]
  obtain ⟨t,ht,small⟩ := witness (card_image_of_injective univ vertex_injective)
    (card_univ.le) (hp.trans_ne one_ne_zero) zero_le_one mesh
  refine ⟨t,?_,by simpa using small⟩
  by_contra h
  simp [rainbow,h] at ht

end Subdivision

open Subdivision

/-- The open-cover form of the simplex lemma, also known as KKM. -/
theorem simplexOpen {A : Type*} [Fintype A] [Nonempty A]
    (U : A → Set (TestSimplex A)) (hU : ∀ a, IsOpen (U a))
    (cover : ∀ p : TestSimplex A, ∃ a, 0 < p.val a ∧ p ∈ U a) :
    ∃ p, ∀ a, p ∈ U a := by
  classical
  let W := fun a => {p : TestSimplex A | 0 < p.val a} ∩ U a
  have hopen : ∀ a, IsOpen (W a) := fun a =>
    (isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter (hU a)
  have hcover : Set.univ ⊆ ⋃ a, W a := fun p _ => Set.mem_iUnion.mpr (cover p)
  let := compact_simplex A
  obtain ⟨d,hd,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcover
  choose c hc using fun p => hball p (Set.mem_univ p)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (ratio_lt_one A)
  obtain ⟨t,ht,small⟩ := small_rainbow c
    (fun p => (hc p (Metric.mem_ball_self hd)).1) n
  have hmem (i : A) : ∃ y ∈ t, c y = i := mem_image.mp (ht.symm ▸ mem_univ i)
  obtain ⟨x,hx,_⟩ := hmem (Classical.arbitrary A)
  refine ⟨x,fun a => ?_⟩
  obtain ⟨y,hy,rfl⟩ := hmem a
  exact (hc y (Metric.mem_ball.mpr ((small x hx y hy).trans_lt hn))).2

/-- Lemma 3.1. Admissibility and nonnegativity are unnecessary here.
They are used only in the application to the permissions. -/
theorem simultaneousHits {A P : Type*} [Fintype A] [Nonempty A]
    (hit : P → A → Prop) (w : TestSimplex A → P → ℝ)
    (hw : ∀ e, Continuous (fun p => w p e))
    (cover : ∀ p : TestSimplex A, ∃ a, 0 < p.val a ∧ ∃ e, hit e a ∧ 0 < w p e) :
    ∃ p, ∀ a, ∃ e, hit e a ∧ 0 < w p e := by
  refine simplexOpen (fun a => {p | ∃ e, hit e a ∧ 0 < w p e}) ?_ cover
  intro a
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun e => ?_
  by_cases h : hit e a
  · simp only [h,true_and]
    exact isOpen_lt continuous_const (hw e)
  · simp [h]

end RotaRectangular
