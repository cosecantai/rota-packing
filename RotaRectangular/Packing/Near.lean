module

public import RotaRectangular.Packing.Shares

/-! Simultaneous normalized degree and operator bounds for the late
restriction at the final main-stage state. The right bound includes
tokens used elsewhere in the row. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound
open RotaPacking.Walk (flat)

namespace RotaPacking.Main

variable {n m : ℕ} {p : Run n m} {a : Log n m} {i : Fin n}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))}

def holeCol (A : Pattern n m) (i : Fin n) : ↥(holesAt A i) → Fin m := Subtype.val

theorem off (A : Pattern n m) (i : Fin n) (j : ↥(holesAt A i)) : j.val ∉ A i :=
  mem_compl.mp j.property

namespace Run

def restrictedMatrix (p : Run n m) (i : Fin n) (a : Log n m) (t : ℕ) :=
  p.view i (holeCol p.A i) (index p.A i) a t

def mixSize (A : Pattern n m) (i : Fin n) := Real.sqrt (density A i * slack A i)

def initialSize (p : Run n m) (i : Fin n) :=
  tolerance p.c * Real.sqrt (p.z / p.b i.val)

structure Near (p : Run n m) (i : Fin n) (a : Log n m) : Prop where
  left : ∀ j ∈ holesAt p.A i,
    |p.share i j a n - slack p.A i| ≤ 4*precision * slack p.A i
  right : ∀ y, |p.amount (holesAt p.A i) i y a n - density p.A i| ≤ precision * density p.A i
  mix : controls (p.restrictedMatrix i a n -
    flat ↥(holesAt p.A i) (Fin (slots p.A i)) (n:ℝ)⁻¹)
    ((2*precision * mixSize p.A i)^2)

theorem Success.initial_norm (h : p.Success a) (i : Fin n) :
    controls (p.restrictedMatrix i a (i.val+1) -
      flat ↥(holesAt p.A i) (Fin (slots p.A i)) (n:ℝ)⁻¹) ((p.initialSize i)^2) := by
  have same : p.restrictedMatrix i a (i.val+1) = p.restrictedMatrix i a i.val := by
    ext x y
    simp only [restrictedMatrix,view,submatrix_apply,holeCol,value,weights,of_apply,
      h.unchanged (off p.A i x)]
  rw [same]
  exact Norm.restrict (h.control i).1 (sq_nonneg _) (f:=holeCol p.A i)
    Subtype.val_injective (index_inj _ _ _)

def matrixBad (p : Run n m) (i : Fin n) :=
  p.viewFail (i.val+1) n i (holeCol p.A i) (index p.A i) (p.b n) (2*slack p.A i) 1200

theorem near (w : p.RegularTime n (p.b n)) (s : Restricted p q i) (h : p.Success a)
    (left : ∀ j ∈ holesAt p.A i, p.shareGood i j a)
    (right : ∀ y, p.stable (p.b n) n (holesAt p.A i) i y a)
    (good : ¬ p.matrixBad i a) : p.Near i a := by
  have bnd (t : ℕ) (ht : t ≤ n) (y : Fin n) :
      |p.amount (holesAt p.A i) i y a t - density p.A i| ≤ precision * density p.A i :=
    (right y t ht (p.restrict h.history ht)).trans s.right
  refine ⟨fun j hj => left j hj n i.isLt le_rfl,bnd n le_rfl,?_⟩
  have ok : p.viewGood (i.val+1) n i (holeCol p.A i) (index p.A i) (2*slack p.A i) a := by
    refine ⟨h.history,fun t ht low => ⟨?_,?_⟩⟩
    · intro x
      exact close_to_slack s.toLateStep (left x.val x.property t.val low ht.le)
    · intro y
      have bd := (abs_le.mp (bnd t.val ht.le (index p.A i a y))).2
      have lim := density_le (A:=p.A) w.width i
      change p.amount (holesAt p.A i) i (index p.A i a y) a t.val ≤ _
      unfold precision at bd
      linarith [s.initial.slack]
  have later := of_not_not (fun no => good ⟨ok,no⟩)
  let d := precision * mixSize p.A i
  have n0 : 0 ≤ d := mul_nonneg precision_pos.le (Real.sqrt_nonneg _)
  have n1 : 0 ≤ initialSize p i := by unfold initialSize tolerance; positivity
  have n2 : 0 ≤ error p.z p.c (p.b n) (2*slack p.A i) (Real.sqrt (2+(1200:ℕ))) := by
    have := w.coefficient
    have := w.rank
    have := w.pos
    have := s.initial.slack
    unfold error Seq.radius stepSize
    positivity
  have old := Norm.grow (h.initial_norm i) (pow_le_pow_left₀ n1 s.start 2)
  have recent := Norm.grow later (pow_le_pow_left₀ n2 s.finish 2)
  have add := Norm.triangle n0 n0 recent old
  change controls (p.restrictedMatrix i a n - p.restrictedMatrix i a (i.val+1) +
    (p.restrictedMatrix i a (i.val+1) - _)) _ at add
  rw [sub_add_sub_cancel,← two_mul,show 2*d = 2*precision*mixSize p.A i by unfold d; ring] at add
  exact add

end Run
end RotaPacking.Main
