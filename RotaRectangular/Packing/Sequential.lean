module

public import RotaRectangular.Packing.Guards

/-! Simultaneous independent representatives in different columns.
The finite exponential potential permits deterministic choices that use
every marked occurrence at most once. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E J C : Type*} [DecidableEq E] [Fintype E] [DecidableEq J]
  [Fintype C] {I : J → Type*} [(j : J) → Fintype (I j)]
  {ρ : J → Finset E → ℕ} {A : (j : J) → I j → Finset E}
  {k : ℕ} {t : ℝ} {g : C → Guard J E}

def allTokens (A : (j : J) → I j → Finset E) (j : J) :=
  univ.biUnion (A j)

/-- When a column is reached, the losses on its monitored sets suffice
to certify the rank-deficit condition for the remaining lists. -/
structure Protected (ρ : J → Finset E → ℕ) (A : (j : J) → I j → Finset E)
    (g : C → Guard J E) (k : ℕ) (t : ℝ) : Prop where
  laws : ∀ j, RankLaw (ρ j)
  sep : ∀ j, Separated (A j)
  top : ∀ j U, ρ j U ≤ Fintype.card (I j)
  pos : 0 < t
  copies : 0 < k
  overlap : ∀ c j, (g c).owner ≠ j → t * hits (g c).watch (allTokens A j) ≤ 1
  survives : ∀ j F, (∀ c, (g c).owner = j → hits (g c).watch F < (g c).limit) →
    Enough (ρ j) (available (A j) F) k

def potential (A : (j : J) → I j → Finset E) (g : C → Guard J E)
    (k : ℕ) (t : ℝ) (T : Finset J) (F : Finset E) :=
  ∑ c, (g c).account (allTokens A) k t T F

theorem next_choice (p : Protected ρ A g k t) {T : Finset J} {F : Finset E} {j : J}
    (hj : j ∉ T) (low : potential A g k t (insert j T) F < 1) :
    ∃ U, Rep (ρ j) (A j) U ∧ Disjoint U F ∧ potential A g k t T (F ∪ U) < 1 := by
  have enough : Enough (ρ j) (available (A j) F) k := by
    apply p.survives
    intro c hc
    apply (g c).safe p.pos (show (g c).owner ∈ insert j T by rw [hc]; simp)
    exact lt_of_le_of_lt (single_le_sum (fun c _ => (g c).account_nn) (mem_univ c)) low
  obtain ⟨w,hw,cap⟩ := representatives (p.laws j) ((p.sep j).available F)
    (p.top j) p.copies enough
  have avg : ∑ U, w U * potential A g k t T (F ∪ U) ≤
      potential A g k t (insert j T) F := by
    unfold potential
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun c _ => (g c).step p.pos hj hw cap
      (available_sub (A j) F) (p.overlap c j)
  obtain ⟨U,hu,lt⟩ := choose_small w hw.nn hw.total _ (avg.trans_lt low)
  exact ⟨U,(hw.support U hu).restore.1,(hw.support U hu).restore.2,lt⟩

theorem sequential_aux (p : Protected ρ A g k t) (T : Finset J) (F : Finset E)
    (low : potential A g k t T F < 1) :
    ∃ Q : J → Finset E, (∀ j ∈ T, Rep (ρ j) (A j) (Q j) ∧ Disjoint (Q j) F) ∧
      (T : Set J).PairwiseDisjoint Q := by
  induction T using Finset.induction_on generalizing F with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert j T hj ih =>
    obtain ⟨U,rep,free,lp⟩ := next_choice p hj low
    obtain ⟨Q,old,dist⟩ := ih _ lp
    let Q' (l : J) := if l = j then U else Q l
    have eq (l : J) (hl : l ∈ T) : Q' l = Q l :=
      ite_eq_right (fun e : l = j => hj (e ▸ hl))
    have self : Q' j = U := by simp [Q']
    have cross (l : J) (hl : l ∈ T) : Disjoint (Q' l) (Q' j) := by
      rw [eq l hl,self]
      exact (old l hl).2.mono_right subset_union_right
    refine ⟨Q',fun l hl => ?_,?_⟩
    · rcases mem_insert.mp hl with rfl|hl
      · rw [self]
        exact ⟨rep,free⟩
      · rw [eq l hl]
        exact ⟨(old l hl).1,(old l hl).2.mono_right subset_union_left⟩
    · intro l hl i hi hn
      change Disjoint (Q' l) (Q' i)
      rcases mem_insert.mp hl with el|hlT
      · subst l
        rcases mem_insert.mp hi with ei|hiT
        · exact (hn ei.symm).elim
        · exact (cross i hiT).symm
      · rcases mem_insert.mp hi with ei|hiT
        · subst i
          exact cross l hlT
        · rw [eq l hlT,eq i hiT]
          exact dist hlT hiT hn

variable [Fintype J]

/-- A deterministic version of Sections 10.3–10.5. It suffices to
budget the initial exponential charges for all witness sets together. -/
theorem sequential (p : Protected ρ A g k t)
    (budget : (∑ c, Real.exp
      (t * (-(g c).limit) + ∑ j, (g c).charge (allTokens A) k t j)) < 1) :
    ∃ Q : J → Finset E, (∀ j, Rep (ρ j) (A j) (Q j)) ∧
      ∀ j l, j ≠ l → Disjoint (Q j) (Q l) := by
  have low : potential A g k t univ ∅ < 1 := by
    simpa [potential,Guard.account,hits] using budget
  obtain ⟨Q,hQ,dist⟩ := sequential_aux p _ _ low
  exact ⟨Q,fun j => (hQ j (mem_univ _)).1,fun j l hl => dist (mem_univ _) (mem_univ _) hl⟩

end RotaPacking
