module

public import RotaRectangular.Packing.Collision

/-! One main step restricted to the active local columns. The reference
tuple is drawn uniformly subject to all its entries being distinct. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.LocalDraw

variable {I Y : Type*} [DecidableEq I] [Fintype I] [Fintype Y]
  {L : I → Finset Y} {b : ℝ} {u : ∀ i, (L i).Nonempty} {f : I → Y}

def raw (u : ∀ i, (L i).Nonempty) : Law (I → Y) :=
  Law.independent (fun i => Law.uniform _ (u i))

def tuple (u : ∀ i, (L i).Nonempty) := (raw u).cond Function.Injective

def feasible (L : I → Finset Y) (f : I → Y) :=
  Function.Injective f ∧ ∀ i, f i ∈ L i

def nominal (L : I → Finset Y) := ∏ i, ((L i).card:ℝ)⁻¹

omit [DecidableEq I] [Fintype Y] in
theorem nominal_pos (u : ∀ i, (L i).Nonempty) : 0 < nominal L :=
  prod_pos (fun i _ => inv_pos.mpr (by exact_mod_cast card_pos.mpr (u i)))

omit [DecidableEq I] [Fintype I] in
theorem marginal_cap (u : ∀ i, (L i).Nonempty) (bound : ∀ i, ((L i).card:ℝ)⁻¹ ≤ b)
    (i : I) (y : Y) : (Law.uniform _ (u i)).w y ≤ b := by
  by_cases h : y ∈ L i
  · rw [Law.uniform_mass _ h]; exact bound _
  · change bit (y ∈ L i) * _ ≤ b
    rw [bit_no h,zero_mul]
    exact le_trans (by positivity) (bound i)

theorem feasible_mass (u : ∀ i, (L i).Nonempty) (ok : feasible L f) :
    (raw u).pr Function.Injective * (tuple u).w f = nominal L := by
  rw [tuple,Law.cond_mul,bit_yes ok.1,mul_one]
  exact prod_congr rfl fun i _ => Law.uniform_mass _ (ok.2 i)

theorem lower (u : ∀ i, (L i).Nonempty) (bn : 0 ≤ b)
    (bound : ∀ i, ((L i).card:ℝ)⁻¹ ≤ b) :
    1 - Law.collisionCost I b ≤ (raw u).pr Function.Injective :=
  Law.distinct_lower (marginal_cap u bound) bn

theorem support (bn : 0 ≤ b) (bound : ∀ i, ((L i).card:ℝ)⁻¹ ≤ b)
    (cheap : Law.collisionCost I b ≤ 1/2) (hit : (tuple u).w f ≠ 0) : feasible L f := by
  have pos : 0 < (raw u).pr Function.Injective := lt_of_lt_of_le (by linarith) (lower u bn bound)
  obtain ⟨inj,nn⟩ := Law.cond_support _ pos hit
  refine ⟨inj,fun i => ?_⟩
  by_contra bad
  change (∏ j, (Law.uniform _ (u j)).w (f j)) ≠ 0 at nn
  exact nn (prod_eq_zero (mem_univ i) (by simp [Law.uniform,bad]))

theorem tuple_mass_lower (u : ∀ i, (L i).Nonempty) (ok : feasible L f) :
    nominal L ≤ (tuple u).w f := by
  rw [← feasible_mass u ok]
  exact mul_le_of_le_one_left ((tuple u).nn _) (Law.pr_le_one _ _)

variable [DecidableEq Y]

def avoid (S : I → Finset Y) (f : I → Y) := ∀ i, f i ∉ S i

def inverseScale (L : I → Finset Y) (S : I → Finset Y) :=
  ∏ i, (1 - ((L i).card:ℝ)⁻¹) ^ (S i).card

def totalSize (S : I → Finset Y) := ∑ i, ((S i).card:ℝ)

omit [DecidableEq I] [Fintype I] in
theorem guard_prob (u : ∀ i, (L i).Nonempty) {S : I → Finset Y} (sub : ∀ i, S i ⊆ L i)
    (i : I) :
    (Law.uniform _ (u i)).pr (· ∈ S i) = (S i).card * ((L i).card:ℝ)⁻¹ := by
  rw [Law.uniform_pr,inter_eq_right.mpr (sub i),div_eq_mul_inv]

omit [DecidableEq Y] in
theorem independent_avoid (u : ∀ i, (L i).Nonempty) (S : I → Finset Y) :
    (raw u).pr (avoid S) = ∏ i, (1 - (Law.uniform _ (u i)).pr (· ∈ S i)) := by
  delta avoid
  simpa [raw,Law.pr_compl] using Law.pr_independent
    (fun i => Law.uniform _ (u i)) univ (fun i x => ¬ x ∈ S i)

theorem raw_avoid (u : ∀ i, (L i).Nonempty) {S : I → Finset Y} (sub : ∀ i, S i ⊆ L i) :
    (raw u).pr (avoid S) ≤ inverseScale L S := by
  rw [independent_avoid]
  apply prod_le_prod₀ (fun i _ => sub_nonneg.mpr (Law.pr_le_one _ _))
  intro i _
  rw [guard_prob u sub]
  have le : 1 ≤ ((L i).card:ℝ) := by exact_mod_cast card_pos.mpr (u i)
  have small := inv_le_one_of_one_le₀ le
  simpa [sub_eq_add_neg] using one_add_mul_le_pow
    (show -2 ≤ -((L i).card:ℝ)⁻¹ by linarith) (S i).card

theorem survival (u : ∀ i, (L i).Nonempty) (bn : 0 ≤ b)
    (bound : ∀ i, ((L i).card:ℝ)⁻¹ ≤ b) (cheap : Law.collisionCost I b ≤ 1/2)
    {S : I → Finset Y} (sub : ∀ i, S i ⊆ L i) (few : totalSize S * b ≤ 1/2) :
    (tuple u).pr (avoid S) ≤
      Real.exp (4 * Law.collisionCost I b * (totalSize S * b)) * inverseScale L S := by
  let K (i : I) := Law.uniform _ (u i)
  let F (i : I) (y : Y) := y ∈ S i
  have sum : ∑ i, (K i).pr (F i) ≤ totalSize S * b := by
    rw [totalSize,sum_mul]
    apply sum_le_sum
    intro i _
    rw [show (K i).pr (F i) = _ from guard_prob u sub i]
    exact mul_le_mul_of_nonneg_left (bound _) (by positivity)
  have low : 1/2 ≤ (raw u).pr (avoid S) := by
    have hit := (raw u).union_bound univ (fun i a => F i (a i)) (A:=fun a => ¬ avoid S a)
      (fun a h => by unfold avoid at h; push Not at h; obtain ⟨i,hi⟩ := h; exact ⟨i,mem_univ _,hi⟩)
    rw [Law.pr_compl] at hit
    have each (i : I) : (raw u).pr (fun a => F i (a i)) = (K i).pr (F i) := Law.eval_pr K i _
    simp_rw [each] at hit
    linarith
  have bd := Law.distinct_avoid (marginal_cap u bound) bn cheap F
  have eq : (∏ i, (1 - (K i).pr (F i))) = (raw u).pr (avoid S) := (independent_avoid u S).symm
  rw [show (∏ i, (1 - (Law.uniform _ (u i)).pr (F i))) = _ from eq] at bd
  have cn : 0 ≤ Law.collisionCost I b := by unfold Law.collisionCost; positivity
  have an : 0 ≤ totalSize S * b := mul_nonneg (sum_nonneg fun _ _ => by positivity) bn
  have up := raw_avoid u sub
  refine bd.trans ?_
  have e := Real.add_one_le_exp (4 * Law.collisionCost I b * (totalSize S * b))
  have be := mul_le_mul_of_nonneg_left sum (show 0 ≤ 2 * Law.collisionCost I b by positivity)
  have lb := mul_le_mul_of_nonneg_left (low.trans up) (mul_nonneg cn an)
  change 2 * Law.collisionCost I b * (∑ i, (Law.uniform _ (u i)).pr (F i)) ≤ _ at be
  linarith [mul_le_mul_of_nonneg_right e ((Law.pr_nn _ _).trans up)]

end RotaPacking.LocalDraw
