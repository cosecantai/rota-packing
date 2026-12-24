module

public import RotaRectangular.Packing.LateHallTail
public import RotaRectangular.Packing.RightTail

/-! Elementary finite union accounting with explicit supported
witness extraction. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Law

variable {Ω X : Type*} [Fintype Ω] [Fintype X] {P : Law Ω} {A B : Ω → Prop}
  {I : Type*} [Fintype I] {δ ε : ℝ}

def Fails (P : Law Ω) (δ : ℝ) (A : Ω → Prop) := P.pr (fun x => ¬ A x) ≤ δ

theorem Fails.mono (h : P.Fails δ A) (le : δ ≤ ε) : P.Fails ε A := le_trans h le

theorem Fails.weaken (h : P.Fails δ A) (f : ∀ x, A x → B x) : P.Fails δ B :=
  le_trans (P.pr_mono fun _ no yes => no (f _ yes)) h

theorem Fails.and (h : P.Fails δ A) (g : P.Fails ε B) :
    P.Fails (δ+ε) (fun x => A x ∧ B x) := by
  unfold Fails at *
  exact le_trans (P.union_two fun x no => by tauto) (add_le_add h g)

theorem Fails.guard (h : P.pr (fun x => A x ∧ ¬ B x) ≤ δ) :
    P.Fails δ (fun x => A x → B x) := by
  simpa [Fails] using h

theorem Fails.exclude (h : P.pr A ≤ δ) : P.Fails δ (fun x => ¬ A x) := by
  simpa [Fails] using h

theorem Fails.vacuous (ok : ∀ x, A x) (nn : 0 ≤ δ) : P.Fails δ A := by
  simpa [Fails,Law.pr,ok] using nn

theorem Fails.joint (h : P.Fails δ A) (K : Ω → Law X) :
    (P.joint K).Fails δ (fun x => A x.1) := by
  simpa [Fails,Law.pr,Law.mean_joint] using h

theorem Fails.all {E : I → Ω → Prop} (h : ∀ i, P.Fails δ (E i)) :
    P.Fails (Fintype.card I * δ) (fun x => ∀ i, E i x) := by
  refine (P.union_bound univ (fun i x => ¬ E i x) ?_).trans ?_
  · intro x no
    obtain ⟨i,hi⟩ := not_forall.mp no
    exact ⟨i,mem_univ _,hi⟩
  · simpa using sum_le_sum (s:=univ) (fun i _ => (show P.pr (fun x => ¬ E i x) ≤ δ from h i))

theorem Fails.choose (h : P.Fails δ A) (small : δ < 1) :
    ∃ x, P.w x ≠ 0 ∧ A x := by
  by_contra! no
  have eq : P.pr (fun x => ¬ A x) = 1 := by
    refine Eq.trans ?_ (P.mean_const 1)
    exact P.mean_congr fun x hit => bit_yes (no x hit)
  exact lt_irrefl _ (eq.symm.trans_lt (lt_of_le_of_lt h small))

end RotaPacking.Law
