module

public import RotaRectangular.Packing.EarlyEvents

/-! Per-row risk budget. The event that a selected row has a Hall
witness is only charged on the histories where all its hypotheses
hold. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking.Late

variable {n m : ℕ} {p : Run n m} {s : Parameters n m} {o : Fin n}

def rowPrice (n m : ℕ) (z : ℝ) :=
  rare z + (rare z + (m*rare z + (n*(n*rare z + rare z) + rare z)))

namespace Estimates

variable (w : Estimates p s) (late : o ∉ s.I)
include w late

theorem label_tail (y i : Fin n) :
    p.P.Fails (rare p.z) (fun a => p.Success a → i ≠ o → 0 < s.d.h i →
      ((Local.common p o y (holesAt p.A o ∩ holesAt p.A i) a).card:ℝ) ≤ 2*s.label o) := by
  by_cases active : i ≠ o ∧ 0 < s.d.h i
  · have price := w.common o late i (w.late_of_draw active.2) active.1
    have big : ((100:ℕ):ℝ) ≤ s.label o := by simpa using w.labelLimit o late
    have tail := common_tail w.main w.localScale w.heights w.cost o y
      (holesAt p.A o ∩ holesAt p.A i) (by norm_num : 1 ≤ 100) w.many big
    apply Law.Fails.guard
    refine (Law.pr_mono _ ?_).trans (tail.trans price)
    exact fun _ h => ⟨h.1,lt_of_not_ge fun l => h.2 (fun _ _ => l)⟩
  exact Law.Fails.vacuous (fun _ _ ne pos => False.elim (active ⟨ne,pos⟩)) (rare_pos _).le

theorem labels_good (y : Fin n) :
    p.P.Fails (n*rare p.z) (fun a => p.Success a → overlap p s.d o y (s.label o) a) := by
  refine (Law.Fails.allFin (fun i a => p.Success a → i ≠ o → 0 < s.d.h i →
      ((Local.common p o y (holesAt p.A o ∩ holesAt p.A i) a).card:ℝ) ≤ 2*s.label o)
    (w.label_tail late y)).weaken ?_
  exact fun _ h ok i => h i ok

theorem token_event (y : Fin n) :
    (outcomeLaw p s.d).Fails (n*rare p.z + rare p.z) (fun x => p.Success x.1 →
      ((lostCol p s.d o y x).card:ℝ) ≤ Main.density p.A o*s.r/1000) := by
  let K := fun a => (stage p a).post s.d (usable p a)
  have nonneg : 0 ≤ s.label o := by linarith [w.labelLimit o late]
  have tail := right_tail w.main w.localScale w.heights w.cost w.cells w.cap w.budget w.nonneg
    le_rfl w.one w.rank (w.rightSize o late) nonneg (w.enough o late) y
  refine (((w.labels_good late y).joint K).and (Law.Fails.exclude (tail.trans w.right))).weaken ?_
  exact fun _ h ok => le_of_not_gt fun fail => h.2 ⟨ok,h.1 ok,fail⟩

theorem right_event :
    (outcomeLaw p s.d).Fails (n*(n*rare p.z + rare p.z)) (fun x => p.Success x.1 →
      rightOK p s.r o x.1 x.2) := by
  refine (Law.Fails.allFin (fun y (x : Full s.d m) => p.Success x.1 →
      ((lostCol p s.d o y x).card:ℝ) ≤ Main.density p.A o*s.r/1000)
    (w.token_event late)).weaken ?_
  exact fun _ h ok y => h y ok

theorem left_event :
    (outcomeLaw p s.d).Fails (m*rare p.z) (fun x => p.Success x.1 → leftOK p s.r o x.1 x.2) := by
  let E (j : Fin m) (x : Full s.d m) := p.Success x.1 →
    hits ((stage p x.1).removed x.2 o j) (free (x.1 o)) ≤ slack p.A o*s.r/1000
  have each (j) : (outcomeLaw p s.d).Fails (rare p.z) (E j) := by
    have tail := left_tail w.main (w.restriction o late).toLateStep w.heights.pos w.budget
      (w.leftSize o late) w.size w.localScale w.one j
    exact (Law.Fails.exclude (tail.trans w.left)).weaken
      (fun _ h ok => le_of_not_gt (fun bad => h ⟨ok,bad⟩))
  exact (Law.Fails.allFin E each).weaken (fun _ h ok j _ => h j ok)

theorem row_event :
    (outcomeLaw p s.d).Fails (rowPrice n m p.z) (fun x => p.Success x.1 → coversRow p.A x.2 o) := by
  let K := fun a => (stage p a).post s.d (usable p a)
  have near : p.P.Fails (rare p.z) (fun a => p.Success a → p.Near o a) :=
    Law.Fails.guard ((w.main.near_tail (w.restriction o late)).trans
      (Real.exp_le_exp.mpr (by linarith [w.large])))
  have sparse := Law.Fails.guard ((sparse_tail w.main w.localScale w.heights w.cost o le_rfl).trans
    w.sparse)
  have hall := Law.Fails.exclude ((hall_tail w.main w.heights (w.hallScale o late)).trans
    (w.hall o late))
  refine ((near.joint K).and ((sparse.joint K).and ((w.left_event late).and
    ((w.right_event late).and hall)))).weaken ?_
  rintro x ⟨good,small,left,right,no⟩ ok
  exact by_contra fun bad => no ⟨ok,good ok,small ok,left ok,right ok,bad⟩

omit late in
theorem late_events :
    (outcomeLaw p s.d).Fails (n*rowPrice n m p.z)
      (fun x => ∀ o ∉ s.I, p.Success x.1 → coversRow p.A x.2 o) := by
  refine Law.Fails.allFin (fun o (x : Full s.d m) => o ∉ s.I → p.Success x.1 → coversRow p.A x.2 o) ?_
  intro o
  by_cases out : o ∉ s.I
  · exact (w.row_event out).weaken fun _ h _ => h
  exact Law.Fails.vacuous (fun _ no => False.elim (out no))
    (by unfold rowPrice rare; positivity)

end Estimates
end RotaPacking.Late
