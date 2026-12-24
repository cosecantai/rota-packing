module

public import RotaRectangular.Packing.LeftTail

/-! Conditional Hall for actual rows. Freeze the main result and
earlier proposal rows, and expose all cells of this row at once. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 2048
open Finset RotaPacking.Main RotaPacking.Seq

namespace RotaPacking.Late

variable {n m t : ℕ} {p : Run n m} {d : Scheme n} {o : Fin n}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {r : ℝ}
  {a : Log n m} {z : Book d.h m}

structure HallScale (A : Pattern n m) (d : Scheme n) (r : ℝ) (t : ℕ) (o : Fin n) : Prop where
  big : 1 ≤ slack A o*r
  floor : d.w o = slack A o*r/3
  gap : t+(holesAt A o).card ≤ slots A o
  short : (d.h o:ℝ) ≤ slack A o*r/20
  many : 1000 ≤ d.h o
  high : 100*(1+Real.log (slots A o / ((slots A o:ℝ)-(holesAt A o).card))) ≤ d.h o

def hallCost (A : Pattern n m) (r : ℝ) (t : ℕ) (o : Fin n) :=
  (holesAt A o).card * ((((holesAt A o).card:ℝ)+n) * (slack A o*r) + 1) *
    Real.exp (-(10 * (t:ℝ)))

def hallBad (p : Run n m) (d : Scheme n) (r : ℝ) (t : ℕ) (o : Fin n) (x : Full d m) :=
  p.Success x.1 ∧ p.Near o x.1 ∧ Bipartite.Sparse (p.mainLists o x.1) t ∧
    leftOK p r o x.1 x.2 ∧ rightOK p r o x.1 x.2 ∧ ¬ coversRow p.A x.2 o

variable (w : Calibrated p q P) (height : Heights p.A r) (s : HallScale p.A d r t o)
include w height s

theorem actual_hall (ok : p.Success a) (near : p.Near o a)
    (sparse : Bipartite.Sparse (p.mainLists o a) t)
    (left : leftOK p r o a z) (right : rightOK p r o a z) :
    ((stage p a).row d z o (usable p a o)).pr
      (fun x => ¬ Bipartite.Hall (Bipartite.picked (read p.A d.h o x))) ≤ hallCost p.A r t o := by
  have base := w.weighted height s.big ok near
  have reg := regular base left right
  have sparse' := sparse.restrict (H:=(stage p a).graph z o (free (a o))) (fun x =>
    inter_subset_left.trans ((stage p a).prior_sub z x.val o))
  have gap : t+Fintype.card ↥(holesAt p.A o) ≤ (free (a o)).card := by
    rw [ok.free_card,Fintype.card_coe]
    exact s.gap
  have high : 100 * (1+Real.log ((free (a o)).card /
      (((free (a o)).card:ℝ)-Fintype.card ↥(holesAt p.A o)))) ≤ d.h o := by
    rw [ok.free_card,Fintype.card_coe]
    exact s.high
  have tail := reg.hall_tail sparse' gap s.short s.many high
  rw [usable_success ok]
  refine le_trans (Eq.le ((stage p a).row_read d z o (free (a o))
    (fun x => ¬ Bipartite.Hall (Bipartite.picked x)))) ?_
  have hp : 0 < slack p.A o*r/3 := div_pos reg.positive (by norm_num)
  have eq : Bipartite.rowLaw (d.pos o) ((stage p a).graph z o (free (a o))) (d.h o) =
      Bipartite.rowLaw hp ((stage p a).graph z o (free (a o))) (d.h o) := by
    congr 1
    exact s.floor
  rw [eq]
  simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,Nat.cast_add,
    hallCost,mul_assoc] using! tail

theorem hall_after (ok : p.Success a) (near : p.Near o a)
    (sparse : Bipartite.Sparse (p.mainLists o a) t) :
    ((stage p a).post d (usable p a)).pr (fun z =>
      leftOK p r o a z ∧ rightOK p r o a z ∧ ¬ coversRow p.A z o) ≤ hallCost p.A r t o := by
  let C := stage p a
  let K := C.kernel d (usable p a)
  let E : Command n (Action d.h m) Prop := fun _ z x =>
    leftOK p r o a z ∧ rightOK p r o a z ∧
      ¬ Bipartite.Hall (Bipartite.picked (read p.A d.h o x))
  have step (z : Book d.h m) : (K o.val z).pr (E o.val z) ≤ hallCost p.A r t o := by
    by_cases good : leftOK p r o a z ∧ rightOK p r o a z
    · rw [show K o.val z = C.row d z o (usable p a o) from Stage.kernel_at ..]
      exact (Law.pr_mono _ fun _ h => h.2.2).trans
        (actual_hall w height s ok near sparse good.1 good.2)
    have no (x) : ¬ E o.val z x := fun h => good ⟨h.1,h.2.1⟩
    simp only [Law.pr,bit_no (no _),Law.mean_const]
    have pos := s.big
    unfold hallCost
    positivity
  refine le_trans (Law.pr_mono _ ?_) (step_bad K E o.isLt step)
  intro z h
  simpa only [Seq.read,E,leftOK,rightOK,Stage.removed_take,Stage.missing_take,
    Seq.get,dite_eq_left o.isLt,coversRow] using h

theorem hall_tail : (outcomeLaw p d).pr (hallBad p d r t o) ≤ hallCost p.A r t o := by
  rw [outcomeLaw,Law.pr,Law.mean_joint]
  refine (Law.mean_mono _ ?_).trans_eq (Law.mean_const _ _)
  intro a
  by_cases good : p.Success a ∧ p.Near o a ∧ Bipartite.Sparse (p.mainLists o a) t
  · exact (Law.pr_mono _ fun _ h => h.2.2.2).trans
      (hall_after w height s good.1 good.2.1 good.2.2)
  have no (z) : ¬ hallBad p d r t o (a,z) := fun h => good ⟨h.1,h.2.1,h.2.2.1⟩
  simp only [bit_no (no _),Law.mean_const]
  have pos := s.big
  unfold hallCost
  positivity

end RotaPacking.Late
