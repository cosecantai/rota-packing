module

public import RotaRectangular.Packing.Parameters

/-! Simultaneous early safety and main success. All events are now on
the one joint law of main histories and subsequent proposal paths. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking

theorem Law.Fails.allFin {Ω : Type*} [Fintype Ω] {P : Law Ω} {n : ℕ} {b : ℝ}
    (E : Fin n → Ω → Prop) (h : ∀ i, P.Fails b (E i)) :
    P.Fails (n*b) (fun x => ∀ i, E i x) := by
  simpa only [Fintype.card_fin] using Law.Fails.all h

namespace Late

variable {n m : ℕ} {p : Run n m} {s : Parameters n m}

def earlyPrice (m : ℕ) (z : ℝ) :=
  rare z + (rare z + (m*(m*rare z) + m*rare z))

namespace Estimates

variable (w : Estimates p s)
include w

theorem pair_tail (j l : Fin m) :
    p.P.Fails (rare p.z) (fun a => p.Success a → j ≠ l → smallPair p s.I a j l) := by
  by_cases ne : j ≠ l
  · let I := early p.A s.I j ∩ early p.A s.I l
    let T : Finset (Fin m) := {j,l}
    have two : T.card = 2 := by simp [T,ne]
    have short : T.card ≤ s.k := two.trans_le ((by norm_num : 2 ≤ 100).trans w.many)
    have holes : ∀ i ∈ I, focus p.A T i = ∅ := fun _ hi => shared_focus hi
    have prob : ∀ i ∈ I, 1-s.q i = s.u := fun _ hi =>
      w.prob _ (mem_early.mp (mem_inter.mp hi).1).1
    have tail := shared_tail w.main w.localScale w.heights w.cost short holes prob w.marks
      w.pairLimit (le_refl s.k)
    rw [two] at tail
    apply Law.Fails.guard
    refine (Law.pr_mono _ ?_).trans (tail.trans (w.shared j l ne))
    exact fun a h => ⟨h.1,lt_of_not_ge (fun ok => h.2 (fun _ => ok))⟩
  exact Law.Fails.vacuous (fun _ _ h => False.elim (ne h)) (rare_pos _).le

theorem pairs :
    p.P.Fails (m*(m*rare p.z)) (fun a => ∀ j l, p.Success a → j ≠ l → smallPair p s.I a j l) :=
  Law.Fails.allFin (fun j a => ∀ l, p.Success a → j ≠ l → smallPair p s.I a j l)
    (fun j => Law.Fails.allFin _ (w.pair_tail j))

theorem all_columns :
    (outcomeLaw p s.d).Fails (m*rare p.z) (fun x => ∀ j, p.Success x.1 →
      column p s.I j s.copies (s.cut j) s.μ x.1 x.2) := by
  refine Law.Fails.allFin (fun j (x : Full s.d m) => p.Success x.1 →
    column p s.I j s.copies (s.cut j) s.μ x.1 x.2) ?_
  intro j
  exact Law.Fails.guard ((column_failure w.main w.localScale w.cells w.one
    (w.columns j)).trans (w.early_cost j))

theorem early_events :
    (outcomeLaw p s.d).Fails (earlyPrice m p.z)
      (fun x => Safe p s.I s.copies s.freq s.cut s.μ x.1 x.2) := by
  let K := fun a => (stage p a).post s.d (usable p a)
  have main : p.P.Fails (rare p.z) p.Success :=
    w.main.success_tail.trans (Real.exp_le_exp.mpr (by linarith [w.large]))
  have freq : p.P.Fails (rare p.z) (fun a => p.Success a → frequencyGood p s.I s.freq a) :=
    Law.Fails.guard ((frequency_tail w.main w.heights w.frequency).trans w.frequency_cost)
  refine ((main.joint K).and ((freq.joint K).and ((w.pairs.joint K).and w.all_columns))).weaken ?_
  rintro ⟨a,z⟩ ⟨ok,good,pairs,cols⟩
  exact ⟨ok,fun j => cols j ok,fun j l => pairs j l ok,good ok⟩

end Estimates
end Late
end RotaPacking
