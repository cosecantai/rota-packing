module

public import RotaRectangular.Packing.PairTail
public import RotaRectangular.Packing.MarkedSheet

/-! An intersection of two columns in common early hole rows. Use one
moderate-order moment per row, then resample only the unexposed marks. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking

theorem Marks.excess {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    {P : Law Ω} {X : Ω → Finset E} {u : ℝ} {D : Finset E}
    (h : Marks P X (fun _ => u) D) (nn : 0 ≤ u) (t : ℕ) :
    P.pr (fun ω => t < (D ∩ X ω).card) ≤ (D.card * u)^t := by
  rw [← div_one (D.card * u)]
  refine Tuples.fixed_tail (L:=fun ω => D ∩ X ω) zero_lt_one nn ?_ ?_
  · intro ω _ big
    refine ⟨inter_subset_left,?_⟩
    exact_mod_cast (show 1+t ≤ (D ∩ X ω).card by omega)
  intro U sub eq
  refine (P.pr_mono (B:=fun ω => U ⊆ X ω) (fun ω h' => h'.2.trans inter_subset_right)).trans ?_
  simp [h U sub,eq]

namespace Main.Local

variable {n m k t : ℕ} {p : Run n m} {r b u : ℝ}
  {T : Finset (Fin m)} {I : Finset (Fin n)} {a : Log n m}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}

def candidates (p : Run n m) (I : Finset (Fin n)) (T : Finset (Fin m)) (a : Log n m) :=
  I.biUnion fun o => (commonTokens p o T a).image (Prod.mk o)

def shared (p : Run n m) (I : Finset (Fin n)) (T : Finset (Fin m)) (a : Log n m) :=
  candidates p I T a ∩ frameMarks a

theorem mem_candidates {e : Token n} :
    e ∈ candidates p I T a ↔ e.1 ∈ I ∧ ∀ j ∈ T, e.2 ∈ (p.board a n j).live e.1 := by
  obtain ⟨i,x⟩ := e
  simp [candidates,commonTokens]

theorem mem_shared {e : Token n} :
    e ∈ shared p I T a ↔ e.1 ∈ I ∧ (∀ j ∈ T, e.2 ∈ (p.board a n j).live e.1) ∧
      e.2 ∉ (a e.1).1 := by
  simp [shared,mem_candidates,frameMarks,and_assoc]

theorem projected_shared (ok : p.Success a) (holes : ∀ i ∈ I, focus p.A T i = ∅) :
    shared p I T (project p.A T a) = shared p I T a := by
  ext e
  simp only [mem_shared]
  refine and_congr_right fun hi => ?_
  have atRow : (project p.A T a e.1).1 = (a e.1).1 := by simp [project,holes _ hi,see,blank]
  rw [atRow]
  refine and_congr_left fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [Run.board,projected ok.played hj]
  rfl

theorem num_candidates (each : ∀ i ∈ I, ((commonTokens p i T a).card:ℝ) ≤ b) :
    ((candidates p I T a).card:ℝ) ≤ I.card * b := by
  let F := fun o => (commonTokens p o T a).image (Prod.mk o)
  have bound := card_biUnion_le (s:=I) (t:=F)
  refine (Nat.cast_le.mpr bound).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i hi => (Nat.cast_le.mpr card_image_le).trans (each i hi))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

theorem paint_tail (w : ∀ i, Marks (P i) id (fun _ => q i) univ)
    (holes : ∀ i ∈ I, focus p.A T i = ∅) (prob : ∀ i ∈ I, 1-q i = u)
    (nn : 0 ≤ u) (bp : 0 ≤ b) :
    (law (refKernel p P T)).pr (fun a => ((candidates p I T a).card:ℝ) ≤ b ∧
      t < (shared p I T a).card) ≤ (b*u)^t := by
  let Q := law (refKernel p P T)
  rw [Law.pr,fresh,← Q.mean_const ((b*u)^t)]
  apply Q.mean_mono
  intro a
  have marks : Marks (marksLaw P) (fun U => frameMarks (paint p.A T a U))
      (fun _ => u) (candidates p I T a) :=
    paint_marks w (fun _ he => holes _ (mem_candidates.mp he).1)
      (fun _ he => prob _ (mem_candidates.mp he).1) a
  have ceq (U : Sheet n) : candidates p I T (paint p.A T a U) = candidates p I T a := by
    ext e
    simp [mem_candidates]
  simp only [shared,ceq]
  by_cases thin : ((candidates p I T a).card:ℝ) ≤ b
  · simp only [thin,true_and]
    refine (marks.excess nn t).trans ?_
    gcongr
  · simp [thin]
    positivity

variable (w : Calibrated p q P) (s : Scale p q k δ)
  (height : Heights p.A r) (cost : costSmall p k)
include w s height cost

theorem shared_tail (short : T.card ≤ k) (holes : ∀ i ∈ I, focus p.A T i = ∅)
    (prob : ∀ i ∈ I, 1-q i = u) (nn : 0 ≤ u) (bp : 0 < b) (few : t ≤ k) :
    p.P.pr (fun a => p.Success a ∧ 100 < (shared p I T a).card) ≤
      2 * (I.card * ((n / b)^t * (2 * (2*r/n)^(T.card*t))) +
        (I.card * (b+t) * u)^100) + Real.exp (-(p.z^3)/2) := by
  let Q := law (refKernel p P T)
  let many (i : Fin n) (a : Log n m) := b + t < (commonTokens p i T a).card
  let large (a : Log n m) := ∃ i ∈ I, many i a
  let bad (a : Log n m) := 100 < (shared p I T a).card
  let low (a : Log n m) := ((candidates p I T a).card:ℝ) ≤ I.card * (b+t)
  have cover (a : Log n m) (h : bad a) : large a ∨ low a ∧ bad a := by
    by_cases yes : large a
    · exact Or.inl yes
    exact Or.inr ⟨num_candidates (fun i hi => le_of_not_gt (fun big => yes ⟨i,hi,big⟩)),h⟩
  have first : Q.pr large ≤ I.card * ((n / b)^t * (2 * (2*r/n)^(T.card*t))) := by
    refine (Q.union_bound I many (fun _ h => h)).trans ((sum_le_sum fun i _ =>
      tokens_tail w s height cost i short few bp).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
  refine (compare_local w s short _ bad ?_).trans ?_
  · intro a _ h
    exact ⟨h.1,by unfold bad; rw [projected_shared h.1 holes]; exact h.2⟩
  · have second := paint_tail (t:=100) w.marks holes prob nn
      (show 0 ≤ (I.card:ℝ) * (b+t) by positivity)
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((Q.union_two cover).trans (add_le_add first second)) (by norm_num)) _

end Main.Local
end RotaPacking
