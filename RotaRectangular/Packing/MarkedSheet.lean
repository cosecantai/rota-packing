module

public import RotaRectangular.Packing.FreshMarks

/-! The full collection of marks on local hole rows has the independent
token law. It remains so when the underlying trajectory is fixed. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

namespace Marks

variable {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq E] {P : Law Ω}
  {X : Ω → Finset E} {p : E → ℝ} {U T D : Finset E}

theorem present_absent (h : Marks P X p D) (u : U ⊆ D) (t : T ⊆ D) (dis : Disjoint U T) :
    P.pr (fun a => U ⊆ X a ∧ T ⊆ (X a)ᶜ) =
      (∏ e ∈ U, p e) * ∏ e ∈ T, (1-p e) := by
  induction T using Finset.induction_on generalizing U with
  | empty => simpa using h U u
  | @insert e T ne ih =>
    have et : e ∈ D := t (mem_insert_self ..)
    have sub := (subset_insert e T).trans t
    have du := dis.mono_right (subset_insert e T)
    have di : Disjoint (insert e U) T := disjoint_insert_left.mpr ⟨ne,du⟩
    have out : e ∉ U := fun he => disjoint_left.mp dis he (mem_insert_self ..)
    have eq (a) : bit (U ⊆ X a ∧ insert e T ⊆ (X a)ᶜ) =
        bit (U ⊆ X a ∧ T ⊆ (X a)ᶜ) - bit (insert e U ⊆ X a ∧ T ⊆ (X a)ᶜ) := by
      by_cases yes : e ∈ X a <;> simp [insert_subset_iff,yes]
    have split := ih u sub du
    have split' := ih (insert_subset et u) sub di
    unfold Law.pr at *
    simp_rw [eq]
    rw [Law.mean_sub,split,split',prod_insert out,prod_insert ne]
    ring

theorem complement (h : Marks P X p D) :
    Marks P (fun a => (X a)ᶜ) (fun e => 1-p e) D := by
  intro T ht
  simpa using h.present_absent (empty_subset _) ht (disjoint_empty_left _)

end Marks

namespace Main.Local

variable {n m : ℕ} {P : Fin n → Law (Finset (Fin n))}
  {q : Fin n → ℝ} {D : Finset (Token n)} {p : ℝ}

def marked (U : Sheet n) : Finset (Token n) := univ.filter (fun e => e.2 ∉ U e.1)

def frameMarks (a : Log n m) := marked (fun i => (a i).1)

@[simp] theorem mem_marked {e : Token n} {U : Sheet n} :
    e ∈ marked U ↔ e.2 ∉ U e.1 := by simp [marked]

theorem sheet_law (w : ∀ i, Marks (P i) id (fun _ => q i) univ) :
    Marks (marksLaw P) marked (fun e => 1-q e.1) univ := by
  intro S _
  let V (i : Fin n) := S.filter (fun e => e.1 = i)
  let W (i : Fin n) := (V i).image Prod.snd
  have eq (U : Sheet n) : S ⊆ marked U ↔ ∀ i ∈ univ, W i ⊆ (U i)ᶜ := by
    constructor
    · intro h i _ y hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      obtain ⟨he',rfl⟩ := mem_filter.mp he
      exact mem_compl.mpr (mem_marked.mp (h he'))
    · intro h e he
      exact mem_marked.mpr (mem_compl.mp (h e.1 (mem_univ _)
        (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,rfl⟩)))
  have cost (i : Fin n) :
      (P i).pr (fun U => W i ⊆ Uᶜ) = ∏ e ∈ V i, (1-q e.1) := by
    have inj : Set.InjOn Prod.snd (V i : Set (Token n)) := by
      intro e he f hf same
      exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) same
    refine ((w i).complement (W i) (subset_univ _)).trans ?_
    rw [show W i = (V i).image Prod.snd from rfl,prod_image inj]
    exact prod_congr rfl (fun e he => by rw [(mem_filter.mp he).2])
  simp_rw [eq]
  unfold marksLaw
  rw [Law.pr_independent (X := fun _ : Fin n => Finset (Fin n)) P univ
    (fun i U => W i ⊆ Uᶜ)]
  simp_rw [cost]
  exact prod_fiberwise_of_maps_to (fun e (_ : e ∈ S) => mem_univ e.1) _

theorem paint_marks {A : Pattern n m} {T : Finset (Fin m)}
    (w : ∀ i, Marks (P i) id (fun _ => q i) univ)
    (loc : ∀ e ∈ D, focus A T e.1 = ∅) (prob : ∀ e ∈ D, 1-q e.1 = p)
    (a : Log n m) : Marks (marksLaw P) (fun U => frameMarks (paint A T a U)) (fun _ => p) D := by
  intro S sub
  have eq (U : Sheet n) : S ⊆ frameMarks (paint A T a U) ↔ S ⊆ marked U := by
    have mem (e : Token n) (he : e ∈ S) :
        e ∈ frameMarks (paint A T a U) ↔ e ∈ marked U := by
      simp [frameMarks,paint_coins a U (loc e (sub he))]
    exact ⟨fun h _ he => (mem _ he).mp (h he),fun h _ he => (mem _ he).mpr (h he)⟩
  simp_rw [eq]
  refine (sheet_law w S (subset_univ _)).trans ?_
  exact prod_congr rfl fun e he => prob e (sub he)

end Main.Local
end RotaPacking
