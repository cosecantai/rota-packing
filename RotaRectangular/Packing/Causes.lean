module

public import RotaRectangular.Packing.Removed

/-! A deterministic label on each lost edge. A loss has an earlier
cause row and the inverse deletion map at its particular draw is
predictable from the row history and its own cell prefix. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Column

namespace RotaPacking.Late

variable {n m R t u : ℕ} {h : Fin n → ℕ} {i o y : Fin n} {j : Fin m}
  {C D : Stage n m} {z v : Book h m} {U : Fin n → Finset (Fin n)}

def place (z : Book h m) (i : Fin n) (w : Path (h i) (Option (Fin n))) : Book h m :=
  Function.update z i (Function.update default i (fun _ => w))

namespace Stage

def target (C : Stage n m) (z : Book h m) (j : Fin m) (i o y : Fin n)
    (u : ℕ) (w : Path (h i) (Option (Fin n))) :=
  Column.source (C.rank j) (C.temp (place z i w) j (C.clk h j i.val + u)) i o y

def deletes (C : Stage n m) (z : Book h m) (o y : Fin n) (j : Fin m) (i : Fin n) :=
  i.val < o.val ∧ j ∈ holesAt C.A i ∧
    ∃ u < h i, Seq.get (z i i j) u = some (Column.source (C.rank j)
      (C.temp z j (C.clk h j i.val + u)) i o y)

def cause (C : Stage n m) (z : Book h m) (o y : Fin n) (j : Fin m) : Fin n := by
  classical
  exact if ex : ∃ i, C.deletes z o y j i then ex.choose else o

theorem first_loss {f : ℕ → Prop} (beginning : f 0) (out : ¬ f t) :
    ∃ s < t, f s ∧ ¬ f (s+1) := by
  induction t with
  | zero => exact (out beginning).elim
  | succ t ih =>
    by_cases last : f t
    · exact ⟨t,Nat.lt_succ_self _,last,out⟩
    obtain ⟨s,hs,hit⟩ := ih last
    exact ⟨s,Nat.lt_succ_of_lt hs,hit⟩

theorem has_cause (cl : C.clean z U j) (valid : Valid (C.ρ j) (C.S j) R)
    (lost : y ∈ C.removed z o j) : ∃ i, C.deletes z o y j i := by
  obtain ⟨live,out⟩ := mem_sdiff.mp lost
  obtain ⟨t,ht,inside,absent⟩ := first_loss (f:=fun t => y ∈ (C.temp z j t).live o)
    (t:=C.clk h j o.val) live out
  have lower := ht.trans_le (offset_mono _ o.isLt.le)
  obtain ⟨i,u,slot,rfl⟩ := position lower
  have lt : i.val < o.val := by
    by_contra! rev
    exact (not_lt_of_ge (le_trans (offset_mono _ rev) (Nat.le_add_right _ _))) ht
  obtain ⟨hole,small⟩ := charged.mp slot
  refine ⟨i,lt,hole,u,small,?_⟩
  have ok := cl.legal valid lower.le
  have active := ok.valid valid
  erw [C.temp_step z slot] at absent
  cases eq : Seq.get (z i i j) u with
  | none =>
    rw [eq] at absent
    exact (absent inside).elim
  | some x =>
    have mem : x ∈ (C.temp z j (C.clk h j i.val+u)).live i :=
      cl.legal valid le_rfl _ lower i x (by rw [source_at _ slot,eq]; rfl)
    rw [eq] at absent
    exact congrArg some (by_contra fun ne => absent ((active.deletion mem inside).mpr ne))

theorem cause_spec (cl : C.clean z U j) (valid : Valid (C.ρ j) (C.S j) R)
    (lost : j ∈ C.missing z o y) : C.deletes z o y j (C.cause z o y j) := by
  have ex := has_cause cl valid (mem_filter.mp lost).2
  rw [cause,dite_eq_left ex]
  exact ex.choose_spec

theorem target_eq (C : Stage n m) (z : Book h m) (o y : Fin n)
    (slot : u < charge C.A h j i) :
    C.target (Seq.take i.val z) j i o y u (Seq.take u (z i i j)) =
      Column.source (C.rank j) (C.temp z j (C.clk h j i.val+u)) i o y := by
  unfold target
  congr 1
  apply C.temp_known slot
  · intro l lt
    have ne : l ≠ i := fun e => Nat.lt_irrefl _ (e ▸ lt)
    simp [place,Seq.take,ne,lt]
  · simp [place]
    apply take_iff.mpr
    intro k hk
    simp [get_take,hk]

theorem deletes_transfer (eq : C.A = D.A) (rank : C.ρ = D.ρ) (same : C.S j = D.S j)
    (past : ∀ i, z i i j = v i i j) (hit : C.deletes z o y j i) :
    j ∈ holesAt D.A i ∧ ∃ u < h i, Seq.get (v i i j) u =
      some (D.target (Seq.take i.val v) j i o y u (Seq.take u (v i i j))) := by
  obtain ⟨_,hole,u,hu,atU⟩ := hit
  rw [eq] at hole
  refine ⟨hole,u,hu,?_⟩
  rw [D.target_eq v o y (charged.mpr ⟨hole,hu⟩)]
  rw [past,temp_agree eq rank same past,Stage.rank,rank,same,clk,eq] at atU
  exact atU

end Stage
end RotaPacking.Late
