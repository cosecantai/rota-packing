module

public import RotaRectangular.Packing.Replay

/-! P12 on a successful event. Its actual path is paired with the local
choices read off from it. Failed paths require no density identity. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking.Replay

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Inhabited A] [Inhabited B] {n : ℕ}
  {P : Kernel n B} {Q : Kernel n A} {R : Rest n A B} {r : Factor n A B}
  {δ : ℕ → ℝ} {θ : ℝ}

structure Close (Q : Kernel n A) (r : Factor n A B) (δ : ℕ → ℝ) : Prop where
  nn : ∀ i < n, ∀ a b x, 0 ≤ r i a b x
  mean : ∀ i < n, ∀ a b, (Q i a).mean (r i a b) ≤ 1
  bound : ∀ i < n, ∀ a b x, |r i a b x - 1| ≤ δ i

def Agrees (P : Kernel n B) (Q : Kernel n A) (R : Rest n A B) (r : Factor n A B)
    (a : Path n A) (b : Path n B) :=
  ∀ i < n, (P i (take i b)).w (get b i) =
    (Q i (take i a)).w (get a i) * (R i (take i a) (take i b) (get a i)).w (get b i) *
      r i (take i a) (take i b) (get a i)

theorem factor_path {a : Path n A} {b : Path n B} (h : Agrees P Q R r a b) :
    (law P).w b = (joint Q R).w (a,b) * density (increment r) n (a,b) := by
  change prob P n b = prob Q n a * prob (replay R a) n b * _
  unfold density prob
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i hi => h i (mem_range.mp hi)

theorem compare (near : Close Q r δ) (big : 12 ≤ θ)
    (small : ∀ t < n, θ * δ t ≤ 1)
    (budget : θ^2 * (∑ t ∈ range n, (δ t)^2) ≤ θ / 20)
    (E : Path n B → Prop) (A' : Pair n A B → Prop)
    (project : Path n B → Path n A)
    (test : ∀ b, (law P).w b ≠ 0 → E b →
      Agrees P Q R r (project b) b ∧ A' (project b,b)) :
    (law P).pr E ≤ 2 * (joint Q R).pr A' + Real.exp (-θ / 2) := by
  let lift (b : Path n B) := (project b,b)
  let B' (p : Pair n A B) := (law P).w p.2 ≠ 0 ∧ E p.2 ∧ p.1 = project p.2
  have eq : (law P).pr E = ((law P).map lift).pr B' := by
    rw [Law.pr_map]
    exact (law P).pr_eq _ _ (fun b hb => by simp [B',lift,hb])
  have ratio (p : Pair n A B) (hp : B' p) :
      ((law P).map lift).w p ≤ (joint Q R).w p * density (increment r) n p := by
    obtain ⟨a,b⟩ := p
    obtain ⟨hw,h,hp⟩ := hp
    change a = project b at hp
    subst a
    rw [Law.mass_map,← factor_path (test _ hw h).1,← Law.pr_singleton]
    exact (law P).pr_mono (fun _ he => congrArg Prod.snd he)
  have inc : (joint Q R).pr B' ≤ (joint Q R).pr A' := by
    apply Law.pr_mono
    rintro ⟨a,b⟩ ⟨hw,h,hp⟩
    change a = project b at hp
    subst a
    exact (test _ hw h).2
  rw [eq]
  have ll := likelihood Q R near.nn near.mean near.bound
  exact (ll.compare big small budget B' ratio).trans (by gcongr)

def byStep (P : Kernel n B) (Q : Kernel n A)
    (go : ℕ → Path n A → Path n B → Prop)
    (π : ℕ → Path n A → Path n B → B → A)
    (G : ℕ → Path n A → Path n B → B → Prop) : Factor n A B := by
  classical
  exact fun i a b x =>
    if go i a b then ratio (P i b) (Q i a) (π i a b) (G i a b) x else 1

variable {go : ℕ → Path n A → Path n B → Prop}
  {π : ℕ → Path n A → Path n B → B → A}
  {G : ℕ → Path n A → Path n B → B → Prop}

omit [DecidableEq A] [DecidableEq B] [Inhabited A] [Inhabited B] in
theorem close_steps (dn : ∀ t < n, 0 ≤ δ t)
    (test : ∀ i < n, ∀ a b, go i a b → ∀ x,
      |ratio (P i b) (Q i a) (π i a b) (G i a b) x - 1| ≤ δ i) :
    Close Q (byStep P Q go π G) δ := by
  classical
  constructor
  · intro i _ a b x
    unfold byStep
    split
    · exact ratio_nn ..
    · norm_num
  · intro i _ a b
    delta byStep
    by_cases ok : go i a b
    · simpa [ok] using ratio_mean (P i b) (Q i a) (π i a b) (G i a b)
    · simp [ok]
  · intro i hi a b x
    by_cases ok : go i a b
    · simpa [byStep,ok] using test i hi a b ok x
    · simpa [byStep,ok] using dn i hi

omit [DecidableEq A] [DecidableEq B] in
theorem agree_steps {a : Path n A} {b : Path n B}
    (success : ∀ i < n, go i (take i a) (take i b) ∧
      G i (take i a) (take i b) (get b i) ∧
      π i (take i a) (take i b) (get b i) = get a i ∧
      (Q i (take i a)).w (get a i) ≠ 0 ∧
      R i (take i a) (take i b) (get a i) =
        rest (P i (take i b)) (π i (take i a) (take i b)) (G i (take i a) (take i b)) (get a i)) :
    Agrees P Q R (byStep P Q go π G) a b := by
  classical
  intro i hi
  obtain ⟨ok,pass,pr,hit,eq⟩ := success _ hi
  rw [eq]
  simp only [byStep,ok,↓reduceIte,← pr]
  rw [← pr] at hit
  exact factor _ _ _ pass hit

end RotaPacking.Replay
