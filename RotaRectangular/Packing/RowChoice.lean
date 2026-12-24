module

public import RotaRectangular.Packing.Assignment

/-! The random outcome of a main row. The first coordinate records
the allowed set. A missing assignment records failure of its coin tests. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Walk

namespace RotaPacking.Main

abbrev Choice (X Y : Type*) := Finset Y × Option (X → Y)

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y]
  {L : X → Finset Y} {B η q δ b : ℝ} {d h l : ℕ}
  {G : Finset Y → Prop} {P : Law (Finset Y)} {ι : I → X} {f : I → Y}

def padding (X : Type*) [Fintype X] (U : Finset Y) := U.card - Fintype.card X

structure Ready (L : X → Finset Y) (G : Finset Y → Prop) (B η : ℝ) (l h : ℕ) : Prop where
  regular : ∀ U, G U → Regular (full L U (padding X U)) B (U.card:ℝ)⁻¹
  band : ∀ U, G U → Band B (U.card:ℝ)⁻¹ η l h
  small : 4*η+3*B ≤ 1
  bound : 0 ≤ B
  nonneg : 0 ≤ η

def attempt (r : Ready L G B η l h) (U : Finset Y) : Law (Option (X → Y)) := by
  classical
  exact if ok : G U then (matched (r.regular U ok).toStochastic).map some else Law.point none

def choose (r : Ready L G B η l h) (P : Law (Finset Y)) : Law (Choice X Y) :=
  P.joint (attempt r)

def requested (ι : I → X) (f : I → Y) (a : Option (X → Y)) : Prop :=
  a.elim False (assigns ι f)

def played (ι : I → X) (f : I → Y) (a : Choice X Y) := requested ι f a.2

namespace Ready

variable (r : Ready L G B η l h)

omit [Fintype I] in
theorem attempt_hit {U : Finset Y} (ok : G U) (ι : I → X) (f : I → Y) :
    (attempt r U).pr (requested ι f) =
      (matched (r.regular U ok).toStochastic).pr (assigns ι f) := by
  classical
  rw [attempt,dite_eq_left ok,Law.pr_map]
  rfl

omit [Fintype I] in
theorem attempt_fail {U : Finset Y} (fail : ¬ G U) (ι : I → X) (f : I → Y) :
    (attempt r U).pr (requested ι f) = 0 := by
  classical
  rw [attempt,dite_eq_right fail,Law.pr,Law.mean_point]
  exact bit_no id

theorem support_choice {a : Choice X Y} (hit : (choose r P).w a ≠ 0) :
    P.w a.1 ≠ 0 ∧
      ((¬ G a.1 ∧ a.2 = none) ∨ (G a.1 ∧ ∃ g, a.2 = some g ∧
        Function.Injective g ∧ ∀ x, g x ∈ L x ∩ a.1)) := by
  classical
  obtain ⟨U,y⟩ := a
  change P.w U * (attempt r U).w y ≠ 0 at hit
  refine ⟨left_ne_zero_of_mul hit,?_⟩
  have hy := right_ne_zero_of_mul hit
  by_cases ok : G U
  · rw [attempt,dite_eq_left ok,Law.mass_map] at hy
    let M := matched (r.regular U ok).toStochastic
    have ex : ∃ g, some g = y ∧ M.w g ≠ 0 := by
      by_contra no
      apply hy
      refine Eq.trans ?_ (M.mean_const 0)
      apply M.mean_congr
      exact fun g hg => bit_no (fun e => no ⟨g,e,hg⟩)
    obtain ⟨g,rfl,m⟩ := ex
    exact Or.inr ⟨ok,g,rfl,support m⟩
  · rw [attempt,dite_eq_right ok] at hy
    by_cases he : y = none
    · exact Or.inl ⟨ok,he⟩
    · exact (hy (bit_no he)).elim

theorem test_probability (P : Law (Finset Y)) (A : Finset Y → Prop) :
    (choose r P).pr (fun a => A a.1) = P.pr A := by simp [Law.pr,choose,Law.mean_joint]

omit [Fintype I] in
theorem choice_probability (P : Law (Finset Y)) (ι : I → X) (f : I → Y) :
    (choose r P).pr (played ι f) = P.mean (fun U => (attempt r U).pr (requested ι f)) :=
  P.mean_joint _ _

theorem choice_upper (P : Law (Finset Y)) (inj : Function.Injective ι)
    (f : I → Y) (size : Fintype.card I ≤ l+1) :
    (choose r P).pr (played ι f) ≤ (2*B)^(Fintype.card I) := by
  rw [r.choice_probability]
  refine le_trans ?_ (le_of_eq (P.mean_const _))
  apply P.mean_mono
  intro U
  by_cases ok : G U
  · rw [r.attempt_hit ok]
    exact matched_upper (r.regular U ok) (r.band U ok) r.small size inj f
  · rw [r.attempt_fail ok]
    exact pow_nonneg (mul_nonneg (by norm_num) r.bound) _

theorem choice_error (marks : Marks P id (fun _ => q) univ)
    (low : 1/2 ≤ q) (up : q ≤ 1)
    (live : ∀ x, (L x).Nonempty)
    (small : ∀ x, (Fintype.card I:ℝ)^2 ≤ (L x).card)
    (bound : ∀ x, ((L x).card:ℝ)⁻¹ ≤ b) (common : 1/2 ≤ q^Fintype.card I)
    (pass : ∀ U, G U → ∑ i, |fluctuation q (L (ι i)) U| ≤ 1/2)
    (bad : P.pr (fun U => ¬ G U) ≤ δ) (size : Fintype.card I ≤ l+1)
    (cheap : Fintype.card I * (4*η+3*B) ≤ 1)
    (inj : Function.Injective ι) (distinct : Function.Injective f)
    (listed : ∀ i, f i ∈ L (ι i)) :
    |(choose r P).pr (played ι f) - LocalDraw.nominal (L ∘ ι)| ≤
      totalError (Fintype.card I) b δ (2 * Fintype.card I * (4*η+3*B)) *
        LocalDraw.nominal (L ∘ ι) := by
  let S := univ.image f
  have k : S.card = Fintype.card I := by simp [S,card_image_of_injective _ distinct]
  have eps : 0 ≤ (2 * Fintype.card I * (4*η+3*B) : ℝ) :=
    mul_nonneg (by positivity) (by linarith [r.nonneg,r.bound])
  rw [r.choice_probability]
  refine early_marginal marks low up (subset_univ S) (fun _ => subset_univ _)
    (fun i => live (ι i)) k (by intro i; rw [k]; exact small _) (fun i => bound (ι i))
    (by rwa [k]) pass bad eps ?_ ?_
  · intro U fail
    by_cases ok : G U
    · rw [r.attempt_hit ok,matched,Law.pr_map]
      have no (M : Matching X U (padding X U)) : ¬ assigns ι f (chosen M) := by
        intro hit
        apply fail
        refine ⟨ok,?_⟩
        intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact (hit i) ▸ (M (.inl (ι i))).property
      simp [Law.pr,no]
    · exact r.attempt_fail ok ι f
  · intro U ok sub
    rw [r.attempt_hit ok]
    exact matched_error (r.regular U ok) (r.band U ok) r.small size cheap inj distinct listed
      (fun i => sub (mem_image_of_mem f (mem_univ i)))

end Ready
end RotaPacking.Main
