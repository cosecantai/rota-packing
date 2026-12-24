module

public import RotaRectangular.Packing.Average
public import RotaRectangular.Packing.MarkError
public import RotaRectangular.Packing.LocalDraw

/-! P4 for early rows, assuming the relative switch estimate at each
passing coin outcome. Conditioning is only on the specified tokens being
unmarked. The failed tests are included as zero mass. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Reciprocal RotaPacking.LocalDraw

namespace RotaPacking

variable {Ω I Y : Type*} [Fintype Ω] [Fintype I] [DecidableEq Y]
  {P : Law Ω} {X : Ω → Finset Y} {q δ ε b : ℝ} {D S : Finset Y}
  {G : Ω → Prop} {L : I → Finset Y} {x : Ω → ℝ}

def allowedMass (L : I → Finset Y) (M : Finset Y) :=
  ∏ i, (hits (L i) M)⁻¹

theorem normalize (live : ∀ i, (L i).Nonempty) (pos : 0 < q)
    (M : Finset Y) :
    allowedMass L M = nominal L / q^(Fintype.card I) *
      product (fun i => fluctuation q (L i) M) := by
  have norm (i : I) : 1 + fluctuation q (L i) M =
      hits (L i) M * (((L i).card:ℝ) * q)⁻¹ := by
    have cp : 0 < ((L i).card : ℝ) := by exact_mod_cast card_pos.mpr (live i)
    rw [fluctuation,sub_mul,mul_inv_cancel₀ (mul_pos cp pos).ne']
    ring
  have k : q^(Fintype.card I) = ∏ _i : I, q := by simp
  rw [nominal,k,← prod_div_distrib,product,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have cp : 0 < ((L i).card : ℝ) := by exact_mod_cast card_pos.mpr (live i)
  rw [norm,mul_inv_rev,inv_inv]
  field_simp

theorem Law.mean_condition {B : Ω → Prop} (P : Law Ω)
    (support : ∀ a, ¬ B a → x a = 0) :
    P.mean x = P.pr B * (P.cond B).mean x := by
  rw [P.cond_mean]
  exact P.mean_congr (fun a _ => by by_cases h : B a <;> simp [h, support])

theorem Law.cond_bad {B C : Ω → Prop} (P : Law Ω)
    (pos : 1/2 ≤ P.pr B) (fail : P.pr C ≤ δ) :
    (P.cond B).pr C ≤ 2*δ := by
  have eq := P.cond_pr B C
  have m := P.pr_mono (A:=fun a => B a ∧ C a) (B:=C) (fun _ h => h.2)
  linarith [mul_le_mul_of_nonneg_right pos ((P.cond B).pr_nn C)]

def coinError (k : ℕ) (b δ : ℝ) :=
  meanCost k (2 * k * b) (16 * b) (2 * δ)

theorem coin_average (marks : Marks P X (fun _ => q) D)
    (low : 1/2 ≤ q) (up : q ≤ 1) (sub : S ⊆ D) (list : ∀ i, L i ⊆ D)
    (live : ∀ i, (L i).Nonempty) (size : S.card = Fintype.card I)
    (small : ∀ i, (S.card:ℝ)^2 ≤ (L i).card)
    (bound : ∀ i, ((L i).card:ℝ)⁻¹ ≤ b) (common : 1/2 ≤ q^S.card)
    (pass : ∀ a, G a → ∑ i, |fluctuation q (L i) (X a)| ≤ 1/2)
    (bad : P.pr (fun a => ¬ G a) ≤ δ) :
    |(P.cond (fun a => S ⊆ X a)).mean
      (tested G (fun a i => fluctuation q (L i) (X a))) - 1| ≤
      coinError (Fintype.card I) b δ := by
  have p : 1/2 ≤ P.pr (fun a => S ⊆ X a) := by rw [marks S sub,prod_const]; exact common
  apply average pass (fun _ i => fluctuation_bound low (live i) _) (P.cond_bad p bad)
  · intro i
    have v := (marks.fluctuation_moments low up sub (list i) (live i) (small i)).1
    exact v.trans (by rw [size]; gcongr; exact bound i)
  · intro i
    have v := (marks.fluctuation_moments low up sub (list i) (live i) (small i)).2
    exact v.trans (by gcongr; exact bound i)

def totalError (k : ℕ) (b δ ε : ℝ) :=
  coinError k b δ + ε * (1 + coinError k b δ)

theorem early_marginal (marks : Marks P X (fun _ => q) D)
    (low : 1/2 ≤ q) (up : q ≤ 1) (sub : S ⊆ D) (list : ∀ i, L i ⊆ D)
    (live : ∀ i, (L i).Nonempty) (size : S.card = Fintype.card I)
    (small : ∀ i, (S.card:ℝ)^2 ≤ (L i).card)
    (bound : ∀ i, ((L i).card:ℝ)⁻¹ ≤ b) (common : 1/2 ≤ q^S.card)
    (pass : ∀ a, G a → ∑ i, |fluctuation q (L i) (X a)| ≤ 1/2)
    (bad : P.pr (fun a => ¬ G a) ≤ δ) (en : 0 ≤ ε)
    (zero : ∀ a, ¬ (G a ∧ S ⊆ X a) → x a = 0)
    (step : ∀ a, G a → S ⊆ X a →
      |x a - allowedMass L (X a)| ≤ ε * allowedMass L (X a)) :
    |P.mean x - nominal L| ≤ totalError (Fintype.card I) b δ ε * nominal L := by
  let R (a : Ω) := S ⊆ X a
  let Q := P.cond R
  let C := nominal L / q^(Fintype.card I)
  let F (a : Ω) (i : I) := fluctuation q (L i) (X a)
  have qp : 0 < q := by linarith
  have liveQ : P.pr R = q^(Fintype.card I) := by rw [← size]; exact (marks S sub).trans (prod_const _)
  have mass : 0 < P.pr R := by rw [liveQ]; positivity
  have cp : 0 < C := div_pos (nominal_pos live) (by positivity)
  have close := coin_average marks low up sub list live size small bound common pass bad
  have compare (a : Ω) (ha : Q.w a ≠ 0) :
      |x a - C * tested G F a| ≤ ε * (C * tested G F a) := by
    have hr := (P.cond_support mass ha).1
    by_cases h : G a
    · rw [tested,bit_yes h,one_mul]
      have good := step a h hr
      rw [normalize live qp] at good
      exact good
    · rw [zero a (fun h' => h h'.1),tested,bit_no h]
      simp
  have upper := weighted_average close cp.le en compare
  have norm : P.pr R * C = nominal L := by
    rw [liveQ]
    unfold C
    field_simp
  have eq := P.mean_condition (B:=R) (x:=x) (fun a h => zero a (fun hh => h hh.2))
  rw [eq,← norm,← mul_sub,abs_mul,abs_of_pos mass]
  refine (mul_le_mul_of_nonneg_left upper mass.le).trans_eq ?_
  unfold totalError
  ring

end RotaPacking
