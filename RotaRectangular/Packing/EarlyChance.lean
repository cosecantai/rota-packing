module

public import RotaRectangular.Packing.Survival

/-! The Section 10 failure bound for one fixed local trajectory.
The marks are sampled before the replay. Conditional on each marked
outcome the replay may follow a different law and a different history. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I Ω Γ κ : Type*} [DecidableEq E] [Fintype E] [Fintype I] [DecidableEq I]
  [Fintype Ω] [Fintype Γ] [DecidableEq κ] {ρ : Finset E → ℕ} {L : I → Finset E}
  {P : Law Ω} {X : Ω → Finset E} {D : Finset E} {q β μ : ℝ} {T R k cut : ℕ}

structure MarkScale (q μ : ℝ) (R k cut : ℕ) : Prop where
  prob : 0 ≤ q ∧ q ≤ 1
  big : 20000 ≤ μ
  tiny : 1000000000 * (k : ℝ) ≤ μ
  low : 4 * μ ≤ 5 * R * q
  high : 6 * R * q ≤ 7 * μ
  split : 2 * cut ≤ R
  minimum : 9 * μ ≤ 20 * ((cut : ℝ) + 1) * q

structure Marked (ρ : Finset E → ℕ) (D : Finset E) (L : I → Finset E)
    (Z : Finset E) (R k cut : ℕ) (μ : ℝ) : Prop where
  lists : ∀ i, ((thin L Z i).card : ℝ) ≤ 2 * μ
  groups : rich ρ D R cut L μ Z
  sturdy : ∀ S, S.card ≤ cut → RotaPacking.sturdy ρ (thin L Z) R k μ S

def markCost (i u R : ℕ) (μ : ℝ) :=
  i * Real.exp (-μ / 8) + flatTail i u R μ +
    ((1 + Real.exp (-(μ / 20))) ^ i - 1)

omit [DecidableEq I] in
theorem LiveFamily.initial_groups (h : LiveFamily ρ D R L)
    (marks : Marks P X (fun _ => q) D) (scale : MarkScale q μ R k cut) :
    P.pr (fun a => ∃ S, S.Nonempty ∧ ¬ sturdy ρ (thin L (X a)) R k μ S) ≤
      (1 + Real.exp (-(μ / 20))) ^ Fintype.card I - 1 := by
  apply subset_tail
  intro S
  have nn : 0 ≤ μ := by linarith [scale.big]
  have tiny : 1000 * (k : ℝ) ≤ μ := by linarith [scale.tiny,Nat.cast_nonneg (α := ℝ) k]
  exact (h.sturdy_tail S marks scale.prob nn scale.low (by linarith [scale.high]) tiny).trans_eq
    (congrArg Real.exp (by ring))

theorem LiveFamily.marks_fail (h : LiveFamily ρ D R L)
    (marks : Marks P X (fun _ => q) D) (scale : MarkScale q μ R k cut) :
    P.pr (fun a => ¬ Marked ρ D L (X a) R k cut μ) ≤
      markCost (Fintype.card I) D.card R μ := by
  let big (a : Ω) := ∃ i, 2 * μ < ((thin L (X a) i).card : ℝ)
  let few (a : Ω) := ¬ rich ρ D R cut L μ (X a)
  let bad (a : Ω) := ∃ S, S.Nonempty ∧ ¬ sturdy ρ (thin L (X a)) R k μ S
  have cover (a : Ω) (fail : ¬ Marked ρ D L (X a) R k cut μ) :
      (big a ∨ few a) ∨ bad a := by
    by_contra! none
    apply fail
    refine ⟨fun i => le_of_not_gt (fun hi => none.1.1 ⟨i,hi⟩),not_not.mp none.1.2,?_⟩
    intro S _
    by_cases ne : S.Nonempty
    · exact by_contra (fun no => none.2 ⟨S,ne,no⟩)
    · intro U _ _
      exact Or.inr (by rw [not_nonempty_iff_eq_empty.mp ne,card_empty]; simp)
  have bnd : P.pr big ≤ Fintype.card I * Real.exp (-μ / 8) := by
    let f (i : I) (a : Ω) := 2 * μ < ((thin L (X a) i).card : ℝ)
    have ub := P.union_bound univ f (A := big) (fun _ ⟨i,hi⟩ => ⟨i,mem_univ _,hi⟩)
    refine ub.trans ((sum_le_sum (fun i _ => h.list_tail i marks scale.prob scale.high)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ]
  exact (P.union_two cover).trans (add_le_add
    ((P.union_two (B := big) (C := few) (fun _ ha => ha)).trans
      (add_le_add bnd (h.rich_tail marks scale.prob scale.minimum)))
    (h.initial_groups marks scale))

def earlyCost (i u R : ℕ) (μ : ℝ) := markCost i u R μ +
  ((1 + Real.exp (-(μ / 100000))) ^ i - 1)

/-- The H and Q kernels describe all remaining randomness in the
reference law once the marks on the fixed early live lists are known. -/
theorem LiveFamily.replay_fail (h : LiveFamily ρ D R L)
    (marks : Marks P X (fun _ => q) D) (scale : MarkScale q μ R k cut)
    (nn : 0 ≤ β) (few : 8 * T * β ≤ 1) (short : 4 * T ≤ R)
    (Q : Ω → Law Γ) (H : Ω → ℕ → Γ → κ)
    (run : ∀ a, ProposalRun ρ (Q a) (H a) β T) :
    P.mean (fun a => (Q a).pr (fun b => ¬ (Marked ρ D L (X a) R k cut μ ∧
      Stable (residual ρ ((run a).seen T b)) (thin L (X a)) k cut))) ≤
      earlyCost (Fintype.card I) D.card R μ := by
  let tail := (1 + Real.exp (-(μ / 100000))) ^ Fintype.card I - 1
  have pos : 0 ≤ tail := sub_nonneg.mpr
    (one_le_pow₀ (le_add_of_nonneg_right (Real.exp_pos _).le))
  let bad (a : Ω) := ¬ Marked ρ D L (X a) R k cut μ
  refine le_trans (P.mean_mono (g := fun a => bit (bad a) + tail) ?_) ?_
  · intro a
    by_cases ha : bad a
    · rw [bit_yes ha]
      exact ((Q a).pr_le_one _).trans (le_add_of_nonneg_right pos)
    have good : Marked ρ D L (X a) R k cut μ := not_not.mp ha
    rw [bit_no ha,zero_add]
    exact ((Q a).pr_mono (fun _ no ok => no ⟨good,ok⟩)).trans
      ((run a).all_stable h.law nn few short scale.split scale.big scale.tiny
        good.lists good.sturdy)
  · rw [P.mean_add,P.mean_const]
    exact add_le_add (h.marks_fail marks scale) le_rfl

end RotaPacking
