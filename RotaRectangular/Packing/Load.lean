module

public import RotaRectangular.Packing.Block

/-! A load is a sum of selected entries of the live matrix. We treat
a single row restricted to a token set and a single token restricted to
columns by the same exponential-moment argument. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Main

variable {n m l k : ℕ} {A : Pattern n m} {ρ : Ranks n m} {S : Board n m}
  {d : Fin m → ℕ} {i o : Fin n} {b δ ε γ u : ℝ}
  {Q : Law (Frame n m)} {G : Frame n m → Prop}
  {X : Type} [Fintype X] {f : X → Fin m} {g : X → Fin n}
  {D : Finset X} {Z : Frame n m → Finset X}

def load (S : Board n m) (o : Fin n) (f : X → Fin m) (g : X → Fin n) :=
  ∑ x, value S o (f x) (g x)

def change (Q : Law (Frame n m)) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (G : Frame n m → Prop) (f : X → Fin m) (g : X → Fin n) (a : Frame n m) :=
  ∑ x, clip Q ρ S i o G a (f x) (g x)

theorem load_nn (S : Board n m) (o : Fin n) (f : X → Fin m) (g : X → Fin n) :
    0 ≤ load S o f g := sum_nonneg fun _ _ => value_nn ..

theorem change_eq {a : Frame n m} (support : Q.w a ≠ 0) (ok : G a)
    (ρ : Ranks n m) (S : Board n m) (i o : Fin n) (f : X → Fin m) (g : X → Fin n) :
    change Q ρ S i o G f g a = load (next ρ S i a) o f g - load S o f g := by
  simp [change,load,clip,ok,support,delta,sum_sub_distrib]

namespace Field

variable (r : Field A ρ S d i Q b δ ε l)
include r

theorem load_size (mem : ∀ x, x ∈ D → g x ∈ (S (f x)).live o) :
    D.card * (20/b) ≤ 60 * load S o f g := by
  have lo (x : X) (hx : x ∈ D) : 20/b ≤ 60 * value S o (f x) (g x) := by
    rw [div_le_iff₀ r.pos]
    linarith [r.live_lower (mem x hx)]
  unfold load
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun x _ _ =>
    mul_nonneg (by norm_num) (value_nn ..)))
  simpa using sum_le_sum lo

theorem mean_load (bad : Q.pr (fun a => ¬ G a) ≤ γ) (o : Fin n)
    (f : X → Fin m) (g : X → Fin n) :
    |Q.mean (change Q ρ S i o G f g)| ≤ 4/b * loss b δ ε γ * load S o f g := by
  unfold change load
  rw [Law.mean_sum,mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun _ _ => r.clipped bad ..))

theorem step_load (hits : ∀ x a, x ∈ Z a ↔ trigger A ρ S i o a (f x) (g x))
    (cut : ∀ a, G a → (Z a).card ≤ k) (a : Frame n m) (ha : Q.w a ≠ 0) :
    |change Q ρ S i o G f g a| ≤ 4/b * (load S o f g + (min k (Z a).card : ℕ)) := by
  classical
  have h := r.pos
  by_cases good : G a
  · unfold change
    simp only [clip,bit_yes (And.intro ha good),one_smul]
    refine (abs_sum_le_sum_abs ..).trans
      ((sum_le_sum (fun x _ => r.envelope ha o (f x) (g x))).trans_eq ?_)
    rw [← mul_sum,sum_add_distrib,min_eq_right (cut a good)]
    have eq : ∑ x, bit (trigger A ρ S i o a (f x) (g x)) = ((Z a).card:ℝ) := by
      simp [← hits,bit]
    rw [eq]; rfl
  · simp only [change,clip,good,and_false,bit_no (show ¬False from id),zero_smul,
      Matrix.zero_apply,sum_const_zero,abs_zero]
    have nn := load_nn S o f g
    positivity

theorem scalar (burden : Burden Q D Z (20/b) k)
    (mem : ∀ x, x ∈ D → g x ∈ (S (f x)).live o)
    (hits : ∀ x a, x ∈ Z a ↔ trigger A ρ S i o a (f x) (g x))
    (bad : Q.pr (fun a => ¬ G a) ≤ γ) (cut : ∀ a, G a → (Z a).card ≤ k)
    (small : load S o f g ≤ u) (su : u ≤ 2)
    {μ v L : ℝ} (hm : 4/b * loss b δ ε γ * u ≤ μ)
    (hv : (4/b)^2 * Burden.constant 60 * u ≤ v) (hj : 4/b ≤ L) :
    Seq.Scalar Q (change Q ρ S i o G f g) μ v L := by
  intro θ hs
  let H := change Q ρ S i o G f g
  let s := load S o f g
  have p := r.pos
  have nd := r.rate.fail_nn
  have ne := r.rate.err_nn
  have ng := (Q.pr_nn _).trans bad
  have cn : 0 ≤ loss b δ ε γ := by unfold loss; positivity
  have cap := (mul_le_mul_of_nonneg_left hj (abs_nonneg θ)).trans hs
  have lev (a) (ha : Q.w a ≠ 0) :
      |θ * H a| ≤ |θ| * (4/b) * (s + (min k (Z a).card : ℕ)) := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (r.step_load hits cut a ha) (abs_nonneg _)
  have mgf := burden.mgf (load_nn S o f g) (small.trans su) (by norm_num : (0:ℝ) ≤ 60)
    (r.load_size mem) (by positivity) cap lev
  refine mgf.trans (Real.exp_le_exp.mpr ?_)
  rw [Law.mean_scale,mul_pow,sq_abs]
  apply add_le_add
  · have mean : |Q.mean H| ≤ μ := (r.mean_load bad o f g).trans
      ((mul_le_mul_of_nonneg_left small (by positivity)).trans hm)
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left mean (abs_nonneg _))
  · rw [mul_assoc (θ^2),← mul_assoc ((4/b)^2)]
    have nn := Burden.constant_pos (by norm_num : (0:ℝ) ≤ 60)
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left small (by positivity)).trans hv) (sq_nonneg θ)

end Field
end RotaPacking.Main
