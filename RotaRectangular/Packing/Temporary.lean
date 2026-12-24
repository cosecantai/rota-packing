module

public import RotaRectangular.Packing.Schedule
public import RotaRectangular.Packing.Unpadded

/-! The temporary state is a deterministic function of a single
column's proposal history. The compact position identifies both the
cell and its prefix. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Column RotaPacking.Padded

namespace RotaPacking.Late

structure Stage (n m : ℕ) where
  A : Pattern n m
  ρ : Ranks n m
  S : Board n m

namespace Stage

variable {n m t u a : ℕ} {h : Fin n → ℕ} {j : Fin m} {i l x : Fin n}
  {C D : Stage n m} {z v : Book h m}

def rank (C : Stage n m) (j : Fin m) :=
  residual (C.ρ j) (C.S j).used

def clk (C : Stage n m) (h : Fin n → ℕ) (j : Fin m) := offset (charge C.A h j)

def temp (C : Stage n m) (z : Book h m) (j : Fin m) :=
  drive (C.rank j) (C.S j).restart (Late.source C.A z j)

def prior (C : Stage n m) (z : Book h m) (j : Fin m) (i : Fin n) :=
  C.temp z j (C.clk h j i.val)

def final (C : Stage n m) (z : Book h m) (j : Fin m) := C.temp z j (C.clk h j n)

def props (C : Stage n m) (z : Book h m) (j : Fin m) := (C.final z j).used

theorem temp_step (C : Stage n m) (z : Book h m) (ha : a < charge C.A h j i) :
    C.temp z j (C.clk h j i.val + a + 1) =
      move (C.rank j) (C.temp z j (C.clk h j i.val + a))
        ((Seq.get (z i i j) a).map (Prod.mk i)) := by
  rw [temp,drive_step,clk,source_at z ha]

theorem temp_sub (C : Stage n m) (z : Book h m) (j : Fin m) (i : Fin n)
    (le : t ≤ u) : (C.temp z j u).live i ⊆ (C.temp z j t).live i :=
  drive_mono _ _ _ _ le

theorem prior_sub (C : Stage n m) (z : Book h m) (j : Fin m) (i : Fin n) :
    (C.prior z j i).live i ⊆ (C.S j).live i :=
  C.temp_sub z j i (Nat.zero_le _)

theorem temp_known (C : Stage n m) (ha : a < charge C.A h j i)
    (beforeRows : ∀ o : Fin n, o.val < i.val → z o o j = v o o j)
    (beforeCell : Seq.take a (z i i j) = Seq.take a (v i i j)) :
    C.temp z j (C.clk h j i.val + a) = C.temp v j (C.clk h j i.val + a) := by
  apply drive_known
  intro t ht
  obtain ⟨o,u,hu,rfl⟩ := position (ht.trans (offset_last ha))
  rw [source_at z hu,source_at v hu]
  rcases (before hu ha).mp ht with lt|⟨rfl,lt⟩
  · rw [beforeRows _ lt]
  · rw [take_iff.mp beforeCell u lt]

theorem prior_known (C : Stage n m) (j : Fin m) (i : Fin n)
    (past : ∀ o : Fin n, o.val < i.val → z o o j = v o o j) :
    C.prior z j i = C.prior v j i := by
  apply drive_known
  intro t ht
  obtain ⟨o,u,hu,rfl⟩ := position (ht.trans_le (offset_mono _ i.isLt.le))
  have lo : o.val < i.val := by
    by_contra! hi
    exact (not_lt_of_ge (le_trans (offset_mono _ hi) (Nat.le_add_right _ _))) ht
  rw [source_at z hu,source_at v hu,past _ lo]

@[simp] theorem prior_take (C : Stage n m) (z : Book h m) (j : Fin m) (i : Fin n) :
    C.prior (Seq.take i.val z) j i = C.prior z j i :=
  C.prior_known j i fun _ hi => by simp [Seq.take,hi]

theorem mem_props :
    (i,x) ∈ C.props z j ↔ j ∈ holesAt C.A i ∧ x ∈ seen (h i) (z i i j) := by
  rw [props,final,temp,drive_used,show (C.S j).restart.used = ∅ from rfl,
    or_iff_right (notMem_empty _)]
  constructor
  · rintro ⟨t,ht,e⟩
    obtain ⟨o,u,hu,rfl⟩ := position ht
    rw [source_at z hu,Option.map_eq_some_iff] at e
    obtain ⟨y,hy,f⟩ := e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    exact ⟨(charged.mp hu).1,mem_seen.mpr ⟨u,(charged.mp hu).2,hy⟩⟩
  · rintro ⟨hole,hx⟩
    obtain ⟨u,hu,e⟩ := mem_seen.mp hx
    have a := charged.mpr ⟨hole,hu⟩
    exact ⟨_,offset_last a,by rw [source_at z a,e]; rfl⟩

theorem temp_agree (aA : C.A = D.A) (aρ : C.ρ = D.ρ) (same : C.S j = D.S j)
    (past : ∀ i, z i i j = v i i j) (t : ℕ) :
    C.temp z j t = D.temp v j t := by
  simp only [temp,rank,aA,aρ,same]
  apply drive_known
  intro u _
  simp only [Late.source,past]

theorem prior_agree (aA : C.A = D.A) (aρ : C.ρ = D.ρ) (same : C.S j = D.S j)
    (past : ∀ i, z i i j = v i i j) (i : Fin n) :
    C.prior z j i = D.prior v j i := by
  rw [prior,prior,temp_agree aA aρ same past,clk,clk,aA]

theorem props_agree (aA : C.A = D.A) (aρ : C.ρ = D.ρ) (same : C.S j = D.S j)
    (past : ∀ i, z i i j = v i i j) :
    C.props z j = D.props v j := by
  rw [props,props,final,final,temp_agree aA aρ same past,clk,clk,aA]

end Stage
end RotaPacking.Late
