module

public import RotaRectangular.Packing.Free
public import RotaRectangular.Packing.DummyTail

/-! Explicit disintegration of an unmarked row as a single random
matching. The dummy count is exactly the number of unused tokens of
each specified set. Its target is the sum of the active column slacks. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Walk

namespace RotaPacking.Main

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {n m d l h : ℕ} {D : Finset (Fin m)} {G : Finset (Fin n) → Prop}
  {L : Fin m → Finset (Fin n)} {B η : ℝ} {P : Law (Finset (Fin n))}

def allIn (Y : Type*) [Fintype Y] : Y ↪ ↥(univ : Finset Y) :=
  ⟨fun y => ⟨y,mem_univ _⟩,fun _ _ e => congrArg Subtype.val e⟩

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem allIn_val (y : Y) : (allIn Y y).val = y := rfl

omit [Fintype X] [DecidableEq X] in
theorem all_active (L : X → Finset Y) (x : X) (y : Y) :
    active L univ x (allIn Y y) = weights L x y := by
  simp [active,weights,allIn_val,hit_total]

omit [DecidableEq X] in
theorem target_full (L : X → Finset Y) (T : Finset Y) (hd : 0 < d) :
    target (full L univ d) (dummy X d) (T.map (allIn Y)) =
      ∑ y ∈ T, (1 - ∑ x, weights L x y) := by
  have nz : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [target,sum_comm (f:=fun x y => full L univ d x y),sum_map]
  refine sum_congr rfl fun y _ => ?_
  rw [dummy,sum_map]
  simp only [Function.Embedding.inr_apply,full,dummy_total,mul_div_cancel₀ _ nz,
    slack,all_active]

omit [DecidableEq X] in
theorem count_full (T : Finset Y) (M : Matching X (univ : Finset Y) d) :
    count (dummy X d) (T.map (allIn Y)) M = hits T (unused univ (chosen M)) := by
  rw [count,hits,hits,← bit_sum,← bit_sum,sum_map]
  refine sum_congr rfl fun y _ => ?_
  rw [← unused_iff,allIn_val]

def outcome (D : Finset (Fin m)) (M : Matching ↥D (univ : Finset (Fin n)) d) : Frame n m :=
  extend D (univ,some (chosen M))

theorem count_free (T : Finset (Fin n)) (M : Matching ↥D (univ : Finset (Fin n)) d) :
    count (dummy ↥D d) (T.map (allIn (Fin n))) M = hits T (free (outcome D M)) := by
  rw [outcome,free_extend,count_full]

theorem unmarked (r : Ready (fun j : ↥D => L j) G B η l h) (ok : G univ)
    (marks : Marks P id (fun _ => 1) univ) (E : Frame n m → Prop) :
    (draw r P).pr E =
      (matching (r.regular univ ok).toStochastic).pr (fun M => E (outcome D M)) := by
  rw [draw,Law.pr_map,Law.pr,choose,Law.mean_joint]
  refine Eq.trans ?_ (P.mean_const _)
  apply P.mean_congr
  intro U hit
  rw [full_only marks hit]
  classical
  rw [attempt,dite_eq_left ok,Law.mean_map,matched,Law.mean_map]
  rfl

end RotaPacking.Main
