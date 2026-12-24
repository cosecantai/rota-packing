module

public import RotaRectangular.Packing.Temporary

/-! A proposed token is available when it is contracted. Within one
cell all preceding updates delete exactly their own tokens. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Column RotaPacking.Padded

namespace RotaPacking.Late.Stage

variable {n m t u a d : ℕ} {h : Fin n → ℕ} {j : Fin m} {i l x : Fin n}
  {C : Stage n m} {z : Book h m} {U : Fin n → Finset (Fin n)}

def clean (C : Stage n m) (z : Book h m) (U : Fin n → Finset (Fin n)) (j : Fin m) :=
  ∀ i a, a < charge C.A h j i → ∀ x, Seq.get (z i i j) a = some x →
    x ∈ (C.prior z j i).live i ∩ U i ∧ x ∉ seen a (z i i j)

def legal (C : Stage n m) (z : Book h m) (j : Fin m) (t : ℕ) :=
  Legal (C.rank j) (C.S j).restart (Late.source C.A z j) t

theorem clean.free (cl : C.clean z U j) (e : (i,x) ∈ C.props z j) : x ∈ U i := by
  obtain ⟨hole,yes⟩ := mem_props.mp e
  obtain ⟨u,hu,hx⟩ := mem_seen.mp yes
  exact (mem_inter.mp (cl i u (charged.mpr ⟨hole,hu⟩) x hx).1).2

theorem legal.valid (ok : C.legal z j t) (v : Valid (C.ρ j) (C.S j) d) :
    Valid (C.rank j) (C.temp z j t) (d - tally (Late.source C.A z j) t) :=
  Legal.valid ok v.restart

theorem available (v : Valid (C.ρ j) (C.S j) d)
    (ha : a ≤ charge C.A h j i) (ok : C.legal z j (C.clk h j i.val + a))
    (start : x ∈ (C.prior z j i).live i) (unused : x ∉ seen a (z i i j)) :
    x ∈ (C.temp z j (C.clk h j i.val + a)).live i := by
  induction a with
  | zero => exact start
  | succ a ih =>
    have le : a < charge C.A h j i := ha
    have prev : C.legal z j (C.clk h j i.val + a) := Legal.restrict ok (Nat.le_succ _)
    have ne : x ∉ seen a (z i i j) := by
      intro he
      obtain ⟨k,hk,eq⟩ := mem_seen.mp he
      exact unused (mem_seen.mpr ⟨k,Nat.lt_succ_of_lt hk,eq⟩)
    have inside := ih le.le prev ne
    rw [← Nat.add_assoc,C.temp_step z le]
    cases eq : Seq.get (z i i j) a with
    | none => exact inside
    | some y =>
      have haveY : y ∈ (C.temp z j (C.clk h j i.val + a)).live i :=
        ok (C.clk h j i.val + a) (Nat.lt_succ_self _) i y (by rw [clk,source_at z le,eq]; rfl)
      have neq : x ≠ y := fun hxy => unused (mem_seen.mpr ⟨a,Nat.lt_succ_self _,hxy.symm ▸ eq⟩)
      simp only [Option.map_some,move,play_live,(prev.valid v).same haveY]
      exact mem_erase.mpr ⟨neq,inside⟩

theorem clean.legal (cl : C.clean z U j) (v : Valid (C.ρ j) (C.S j) d)
    (ht : t ≤ C.clk h j n) : C.legal z j t := by
  induction t with
  | zero => exact fun _ hu => False.elim (Nat.not_lt_zero _ hu)
  | succ t ih =>
    have prev := ih (Nat.le_of_succ_le ht)
    intro u hu o y eq
    rcases (Nat.lt_succ_iff.mp hu).eq_or_lt with rfl|lt
    · obtain ⟨i,a,ha,e⟩ := position (show u < C.clk h j n from ht)
      subst u
      rw [source_at z ha,Option.map_eq_some_iff] at eq
      obtain ⟨x,hx,e⟩ := eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨mem,ne⟩ := cl i a ha x hx
      exact available v ha.le prev (mem_inter.mp mem).1 ne
    · exact prev _ lt _ _ eq

theorem clean.independent (cl : C.clean z U j) (v : Valid (C.ρ j) (C.S j) d) :
    C.rank j (C.props z j) = (C.props z j).card :=
  ((cl.legal v le_rfl).valid v).used

end RotaPacking.Late.Stage
