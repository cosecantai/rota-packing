module

public import RotaRectangular.Packing.TemporaryLegal
public import RotaRectangular.Packing.RowSample

/-! Independent proposal samples in each row conditional on the main
path and all earlier proposal rows. The action alphabet has one entry
per possible row, only the diagonal entry is used. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Column RotaPacking.Padded

namespace RotaPacking.Late

structure Scheme (n : ℕ) where
  h : Fin n → ℕ
  w : Fin n → ℝ
  pos : ∀ i, 0 < w i

variable {n m : ℕ} {h : Fin n → ℕ} {A : Pattern n m} {i : Fin n}
  {j : Fin m} {d : Scheme n}

abbrev Draw (A : Pattern n m) (h : Fin n → ℕ) (i : Fin n) :=
  Bipartite.Draws (h i) ↥(holesAt A i) (Fin n)

def emit (A : Pattern n m) (h : Fin n → ℕ) (i : Fin n) (f : Draw A h i) : Action h m :=
  Function.update default i (fun j => if hj : j ∈ holesAt A i then f ⟨j,hj⟩ else default)

@[simp] theorem emit_at (f : Draw A h i) (x : ↥(holesAt A i)) :
    emit A h i f i x.val = f x := by simp [emit,x.property]

def read (A : Pattern n m) (h : Fin n → ℕ) (i : Fin n) (x : Action h m) : Draw A h i :=
  fun j => x i j.val

@[simp] theorem read_emit (f : Draw A h i) : read A h i (emit A h i f) = f := by
  funext j
  simp [read]

namespace Stage

variable {C : Stage n m} {z : Book d.h m} {U : Fin n → Finset (Fin n)}

def graph (C : Stage n m) (z : Book h m) (i : Fin n) (V : Finset (Fin n))
    (x : ↥(holesAt C.A i)) := (C.prior z x.val i).live i ∩ V

def row (C : Stage n m) (d : Scheme n) (z : Book d.h m) (i : Fin n) (V : Finset (Fin n)) :=
  (Bipartite.rowLaw (d.pos i) (C.graph z i V) (d.h i)).map (emit C.A d.h i)

def kernel (C : Stage n m) (d : Scheme n) (U : Fin n → Finset (Fin n)) :
    Kernel n (Action d.h m) :=
  fun t z => if ht : t < n then C.row d z ⟨t,ht⟩ (U ⟨t,ht⟩) else Law.point default

def post (C : Stage n m) (d : Scheme n) (U : Fin n → Finset (Fin n)) :=
  law (C.kernel d U)

@[simp] theorem kernel_at (C : Stage n m) (d : Scheme n) (U : Fin n → Finset (Fin n))
    (z : Book d.h m) (i : Fin n) : C.kernel d U i.val z = C.row d z i (U i) := by
  simp [kernel]

@[simp] theorem graph_take (C : Stage n m) (z : Book h m) (i : Fin n) (V : Finset (Fin n)) :
    C.graph (Seq.take i.val z) i V = C.graph z i V := by
  funext x
  simp [graph]

@[simp] theorem row_take (C : Stage n m) (d : Scheme n) (z : Book d.h m) (i : Fin n)
    (V : Finset (Fin n)) : C.row d (Seq.take i.val z) i V = C.row d z i V := by
  simp [row]

theorem row_read (C : Stage n m) (d : Scheme n) (z : Book d.h m) (i : Fin n)
    (V : Finset (Fin n)) (E : Draw C.A d.h i → Prop) :
    (C.row d z i V).pr (fun a => E (read C.A d.h i a)) =
      (Bipartite.rowLaw (d.pos i) (C.graph z i V) (d.h i)).pr E := by
  simp [row,Law.pr_map]

theorem row_cell (C : Stage n m) (d : Scheme n) (z : Book d.h m) (i : Fin n)
    (V : Finset (Fin n)) (x : ↥(holesAt C.A i)) (E : Path (d.h i) (Option (Fin n)) → Prop) :
    (C.row d z i V).pr (fun a => E (a i x.val)) =
      (sample (d.pos i) (C.graph z i V x)).pr E := by
  rw [row,Law.pr_map]
  simp only [emit_at]
  have h := Law.pr_independent (X:=fun _ : ↥(holesAt C.A i) => Path (d.h i) (Option (Fin n)))
    (fun y => sample (d.pos i) (C.graph z i V y)) {x} (fun _ => E)
  simpa [Bipartite.rowLaw] using h

theorem step_support (hit : (C.post d U).w z ≠ 0) (i : Fin n) :
    (C.row d z i (U i)).w (z i) ≠ 0 := by
  simpa [Seq.get] using past_hit (C.kernel d U) hit i.isLt

theorem cell_support (hit : (C.post d U).w z ≠ 0) (i : Fin n) (x : ↥(holesAt C.A i)) :
    (sample (d.pos i) (C.graph z i (U i) x)).w (z i i x.val) ≠ 0 := by
  rw [← Law.pr_singleton,← C.row_cell d z i (U i) x (fun y => y = z i i x.val)]
  intro zero
  have ineq := (C.row d z i (U i)).pr_mono (A:=fun y => y = z i)
    (B:=fun y => y i x.val = z i i x.val) (fun _ eq => by rw [eq])
  rw [Law.pr_singleton,zero] at ineq
  exact step_support hit i (le_antisymm ineq ((C.row d z i (U i)).nn _))

theorem post_clean (hit : (C.post d U).w z ≠ 0) (j : Fin m) : C.clean z U j := by
  intro i a ha x eq
  obtain ⟨hole,lt⟩ := charged.mp ha
  exact mem_sdiff.mp (supported_step (cell_support hit i ⟨j,hole⟩) lt eq).2

end Stage
end RotaPacking.Late
