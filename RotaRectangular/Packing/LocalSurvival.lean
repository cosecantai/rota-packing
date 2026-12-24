module

public import RotaRectangular.Packing.LocalDraw
public import RotaRectangular.Packing.PathBound

/-! P13, including several prescribed tokens of one row. For each step
we identify the projected tuple law, the forbidden token preimages and
the rank change. The product of rank ratios telescopes exactly. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking.LocalDraw

variable {I Y A : Type*} [DecidableEq I] [Fintype I] [Fintype Y] [DecidableEq Y]
  [Inhabited A] [DecidableEq A] [Fintype A]
  {n : ℕ} {d d' : I → ℕ} {J : Finset I} {b : ℝ}

def scale (d d' f : I → ℕ) := ∏ i, ((d' i : ℝ) / d i)^f i

omit [Fintype Y] [DecidableEq Y] [DecidableEq I] in
theorem scale_nn (d d' f : I → ℕ) : 0 ≤ scale d d' f :=
  prod_nonneg fun _ _ => by positivity

omit [DecidableEq I] in
theorem telescope (d : ℕ → I → ℕ) (f : I → ℕ)
    (pos : ∀ t ≤ n, ∀ i, 0 < d t i) :
    (∏ t ∈ range n, scale (d t) (d (t+1)) f) = scale (d 0) (d n) f := by
  induction n with
  | zero =>
    rw [prod_range_zero]
    symm
    exact prod_eq_one fun i _ => by
      have np : (d 0 i:ℝ) ≠ 0 := by exact_mod_cast (pos _ le_rfl i).ne'
      simp [np]
  | succ n ih =>
    rw [prod_range_succ,ih (fun t ht => pos t (by omega))]
    unfold scale
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have np : (d n i:ℝ) ≠ 0 := by exact_mod_cast (pos _ (by omega) i).ne'
    rw [← mul_pow]
    congr 1
    field_simp

omit [Fintype Y] [DecidableEq Y] [DecidableEq I] in
theorem exact_step (f : I → ℕ) (pos : ∀ i, 0 < d i)
    (update : ∀ i ∈ J, d' i + 1 = d i) (skip : ∀ i ∉ J, d' i = d i)
    (L S : ↥J → Finset Y) (rank : ∀ i, (L i).card = d i)
    (number : ∀ i, (S i).card = f i) :
    inverseScale L S = scale d d' f := by
  let g (i : I) := ((d' i:ℝ) / d i)^f i
  have eq : (∏ i ∈ J, g i) = scale d d' f := by
    refine prod_subset (subset_univ J) (fun i _ hi => ?_)
    have nz : (d i:ℝ) ≠ 0 := by exact_mod_cast (pos i).ne'
    simp [g,skip _ hi,nz]
  rw [← eq,← prod_attach]
  refine prod_congr rfl fun i _ => ?_
  rw [rank,number]
  unfold g
  congr 1
  have nz : (d i:ℝ) ≠ 0 := by exact_mod_cast (pos i).ne'
  have step : (d' i:ℝ) + 1 = d i := by exact_mod_cast update i i.property
  field_simp
  linarith

omit [Inhabited A] [DecidableEq A] in
theorem projected (f : I → ℕ) (pos : ∀ i, 0 < d i)
    (update : ∀ i ∈ J, d' i + 1 = d i) (skip : ∀ i ∉ J, d' i = d i)
    (L S : ↥J → Finset Y) (rank : ∀ i, (L i).card = d i)
    (number : ∀ i, (S i).card = f i) (sub : ∀ i, S i ⊆ L i)
    (bn : 0 ≤ b) (bound : ∀ i ∈ J, (d i:ℝ)⁻¹ ≤ b)
    (cheap : Law.collisionCost ↥J b ≤ 1/2) (few : totalSize S * b ≤ 1/2)
    (Q : Law A) (π : A → ↥J → Y) (u : ∀ i, (L i).Nonempty) (localLaw : Q.map π = tuple u)
    (E : A → Prop) (survives : ∀ x, Q.w x ≠ 0 → E x → avoid S (π x)) :
    Q.pr E ≤ Real.exp (4 * Law.collisionCost ↥J b * (totalSize S * b)) * scale d d' f := by
  rw [← exact_step f pos update skip L S rank number]
  refine le_trans ?_ (survival u bn (by intro i; rw [rank]; exact bound i i.property)
    cheap sub few)
  rw [← localLaw,Law.pr_map]
  exact Q.mean_le (fun x hx => bit_mono (survives _ hx))

omit [DecidableEq I] in
theorem path (K : Kernel n A) (d : ℕ → I → ℕ) (f : I → ℕ)
    (pos : ∀ t ≤ n, ∀ i, 0 < d t i)
    (cost : ℕ → ℝ) (pass : ℕ → Path n A → A → Prop)
    (step : ∀ t < n, ∀ a, (law K).w a ≠ 0 →
      (K t (take t a)).pr (pass t (take t a)) ≤
        Real.exp (cost t) * scale (d t) (d (t+1)) f)
    (S : Path n A → Prop)
    (hit : ∀ a, (law K).w a ≠ 0 → S a → ∀ t < n, pass t (take t a) (get a t)) :
    (law K).pr S ≤ Real.exp (∑ t ∈ range n, cost t) * scale (d 0) (d n) f := by
  let F (t : ℕ) (a : Path n A) (x : A) := bit (pass t a x)
  let C (t : ℕ) := Real.exp (cost t) * scale (d t) (d (t+1)) f
  have upper := payoff_bound K F C (fun _ _ _ => bit_nn _)
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (scale_nn ..)) step le_rfl
  unfold C at upper
  rw [prod_mul_distrib,← Real.exp_sum,telescope d f pos] at upper
  refine le_trans ?_ upper
  apply Law.mean_le
  intro a ha
  by_cases hs : S a
  · rw [bit_yes hs]
    exact le_of_eq (prod_eq_one (fun i hi => bit_yes (hit _ ha hs i (mem_range.mp hi)))).symm
  · rw [bit_no hs]; exact prod_nonneg fun _ _ => bit_nn _

end RotaPacking.LocalDraw
