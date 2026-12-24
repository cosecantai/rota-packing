module

public import RotaRectangular.Packing.Assemble
public import RotaRectangular.Packing.SparseTail

/-! The two proposal loss sets. The first records all tokens removed
at one hole, the second the columns that lost one particular token.
Both are known before sampling the affected row. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Column

namespace RotaPacking.Late

variable {n m : ℕ} {p : Run n m} {a b : Log n m} {T : Finset (Fin m)}
  {o i y : Fin n} {j : Fin m} {h : Fin n → ℕ} {z v : Book h m} {r : ℝ}

namespace Stage

def removed (C : Stage n m) (z : Book h m) (o : Fin n) (j : Fin m) :=
  (C.S j).live o \ (C.prior z j o).live o

def missing (C : Stage n m) (z : Book h m) (o y : Fin n) :=
  (holesAt C.A o).filter (fun j => y ∈ C.removed z o j)

@[simp] theorem removed_take (C : Stage n m) (z : Book h m) (o : Fin n) (j : Fin m) :
    C.removed (Seq.take o.val z) o j = C.removed z o j := by simp [removed]

@[simp] theorem missing_take (C : Stage n m) (z : Book h m) (o y : Fin n) :
    C.missing (Seq.take o.val z) o y = C.missing z o y := by simp [missing]

theorem removed_le (C : Stage n m) (z : Book h m) (o : Fin n) (j : Fin m) :
    (C.removed z o j).card ≤ C.clk h j n := by
  suffices ∀ t, ((C.S j).live o \ (C.temp z j t).live o).card ≤ t from
    (this _).trans (offset_mono _ o.isLt.le)
  intro t
  induction t with
  | zero => simp [temp,drive,restart]
  | succ t ih =>
    rw [temp,drive_step]
    cases Late.source C.A z j t with
    | none => exact ih.trans (Nat.le_succ _)
    | some e =>
      obtain ⟨i,x⟩ := e
      let L := (C.temp z j t).live o
      let y := transfer (C.rank j) (C.temp z j t) i o x
      have sub : (C.S j).live o \ L.erase y ⊆ insert y ((C.S j).live o \ L) := by
        intro e he
        obtain ⟨live,out⟩ := mem_sdiff.mp he
        by_cases eq : e = y
        · simp [eq]
        exact mem_insert_of_mem (mem_sdiff.mpr ⟨live,fun h' => out (mem_erase.mpr ⟨eq,h'⟩)⟩)
      exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right ih _))

theorem removed_project (ok : p.Success b) (same : mask T v = mask T z) (hj : j ∈ T)
    (o : Fin n) :
    (stage p (Local.project p.A T b)).removed v o j = (stage p b).removed z o j := by
  have board : (stage p b).S j = (stage p (Local.project p.A T b)).S j :=
    (Late.agrees ok T).2.2 j hj
  have past (i) : v i i j = z i i j := by rw [← masked v hj,same,masked z hj]
  rw [removed,removed,← board,prior_agree (C:=stage p (Local.project p.A T b)) (D:=stage p b) rfl rfl board.symm past]

end Stage

def leftOK (p : Run n m) (r : ℝ) (o : Fin n) (a : Log n m) (z : Book h m) :=
  ∀ j ∈ holesAt p.A o, hits ((stage p a).removed z o j) (free (a o)) ≤ slack p.A o*r/1000

def rightOK (p : Run n m) (r : ℝ) (o : Fin n) (a : Log n m) (z : Book h m) :=
  ∀ y, (((stage p a).missing z o y).card:ℝ) ≤ Main.density p.A o*r/1000

theorem regular (base : p.weighted o a r) (left : leftOK p r o a z)
    (right : rightOK p r o a z) :
    Bipartite.Regular ((stage p a).graph z o (free (a o))) (free (a o))
      (r*(n:ℝ)⁻¹) (slack p.A o*r) := by
  let C := stage p a
  refine base.regular ?_ ?_ ?_
  · intro x
    exact inter_subset_inter_right (C.prior_sub z x.val o)
  · intro x
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (left x.val x.property)
    intro y hy
    obtain ⟨mem,out⟩ := mem_sdiff.mp hy
    obtain ⟨live,free⟩ := mem_inter.mp mem
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨live,fun h' => out (mem_inter.mpr ⟨h',free⟩)⟩,free⟩
  · intro y hy
    refine le_trans (Nat.cast_le.mpr ?_) (right y)
    apply card_le_card_of_injOn Subtype.val
    · intro x hx
      change x ∈ Bipartite.lost (p.mainLists o a) ((stage p a).graph z o (free (a o))) y at hx
      simp only [Bipartite.lost,mem_filter,mem_univ,true_and] at hx
      obtain ⟨live,out⟩ := hx
      exact mem_filter.mpr ⟨x.property,mem_sdiff.mpr ⟨live,fun h' => out (mem_inter.mpr ⟨h',hy⟩)⟩⟩
    · exact Subtype.val_injective.injOn

end RotaPacking.Late
