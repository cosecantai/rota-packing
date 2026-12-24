module

public import RotaRectangular.Packing.TreeEdges
public import RotaRectangular.Packing.SampleTail

/-! Independent cell sampling in one late row. Bounds are conditional
on a fixed collection of current live lists of the appropriate sizes. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Padded

namespace RotaPacking.Bipartite

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {G : X → Finset Y} {h : ℕ} {w m b c : ℝ} {hw : 0 < w}

abbrev Draws (h : ℕ) (X Y : Type*) := X → Path h (Option Y)

def rowLaw (hw : 0 < w) (G : X → Finset Y) (h : ℕ) : Law (Draws h X Y) :=
  Law.independent (X := fun _ : X => Path h (Option Y)) (fun x => sample hw (G x))

def picked (a : Draws h X Y) (x : X) := seen h (a x)

def edges (G : X → Finset Y) (S : Finset X) (Z : Finset Y) :=
  ∑ x ∈ S, ((G x ∩ Z).card : ℝ)

def roomFor (G : X → Finset Y) (h : ℕ) (w : ℝ) :=
  ∀ x, w + h ≤ (G x).card

theorem cell_ne {a : Draws h X Y} (ha : (rowLaw hw G h).w a ≠ 0) (x : X) :
    (sample hw (G x)).w (a x) ≠ 0 := by
  change (∏ i, (sample hw (G i)).w (a i)) ≠ 0 at ha
  exact fun he => ha (prod_eq_zero (mem_univ x) he)

theorem picked_sub {a : Draws h X Y} (ha : (rowLaw hw G h).w a ≠ 0) (x : X) :
    picked a x ⊆ G x := supported_seen (cell_ne ha x) le_rfl

theorem picked_card {a : Draws h X Y} (room : roomFor G h w)
    (ha : (rowLaw hw G h).w a ≠ 0) (x : X) :
    (picked a x).card = h := supported_full (cell_ne ha x) (room x) le_rfl

theorem forced_row (hw : 0 < w) (room : roomFor G h w)
    (base : 0 < m) (floor : roomFor G h m) (cn : 0 ≤ c) (S : Finset X)
    (Z : Finset Y) (R : X → Finset Y) :
    c ^ (∑ x ∈ S, (R x).card) *
        (rowLaw hw G h).pr (fun a => ∀ x ∈ S, R x ⊆ picked a x ∧ picked a x ⊆ Z) ≤
      Real.exp (h * ((edges G S Z + c * (↑(∑ x ∈ S, (R x).card) : ℝ))/m - S.card)) := by
  let K : X → Law (Path h (Option Y)) := fun x => sample hw (G x)
  let A (x : X) (a : Path h (Option Y)) := R x ⊆ seen h a ∧ seen h a ⊆ Z
  have eq : (rowLaw hw G h).pr (fun a => ∀ x ∈ S, R x ⊆ picked a x ∧ picked a x ⊆ Z) =
      ∏ x ∈ S, (K x).pr (A x) :=
    Law.pr_independent (X := fun _ : X => Path h (Option Y)) K S A
  rw [eq,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  have nn (x : X) (_ : x ∈ S) : 0 ≤ c ^ (R x).card * (K x).pr (A x) :=
    mul_nonneg (pow_nonneg cn _) (Law.pr_nn _ _)
  refine (prod_le_prod₀ nn (fun x _ => forced hw (room x) base (floor x) cn (R x) Z)).trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [← mul_sum,sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,
    mul_one,Nat.cast_sum,edges]

theorem miss_row (hw : 0 < w) (room : roomFor G h w)
    (limit : ∀ x, ((G x).card : ℝ) ≤ b) (S : Finset X) (Z : Finset Y) :
    (rowLaw hw G h).pr (fun a => ∀ x ∈ S, Disjoint (picked a x) Z) ≤
      Real.exp (-(h * edges G S Z / b)) := by
  let K : X → Law (Path h (Option Y)) := fun x => sample hw (G x)
  let A (_ : X) (a : Path h (Option Y)) := Disjoint (seen h a) Z
  have eq : (rowLaw hw G h).pr (fun a => ∀ x ∈ S, Disjoint (picked a x) Z) =
      ∏ x ∈ S, (K x).pr (A x) :=
    Law.pr_independent (X := fun _ : X => Path h (Option Y)) K S A
  rw [eq]
  have each (x : X) (_ : x ∈ S) :
      (K x).pr (A x) ≤ Real.exp (-(h * ((G x ∩ Z).card : ℝ) / b)) := by
    refine (no_hit hw (room x) Z).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact div_le_div_of_nonneg_left (by positivity)
      (by linarith [room x,Nat.cast_nonneg (α:=ℝ) h]) (limit x)
  refine (prod_le_prod₀ (s := S) (fun x _ => Law.pr_nn _ _) each).trans_eq ?_
  rw [← Real.exp_sum]
  simp [sum_neg_distrib,← sum_div,← mul_sum,edges]

end RotaPacking.Bipartite
