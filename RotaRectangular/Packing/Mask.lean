module

public import RotaRectangular.Packing.ProposalKernel
public import RotaRectangular.Packing.Interleave

/-! Restriction of the proposal law to a selected family of columns.
All unselected actions can be discarded even when the initial live
lists of those columns are different. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Padded

namespace RotaPacking

namespace Law

variable {I A B C : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype C]

theorem map_map (P : Law A) (f : A → B) (g : B → C) :
    (P.map f).map g = P.map (fun a => g (f a)) := by
  apply Law.extensional
  intro x
  rw [mass_map,pr_map,mass_map]

theorem mask_independent [Inhabited A] (S : Finset I) (P Q : I → Law A)
    (same : ∀ i ∈ S, P i = Q i) :
    (independent (X:=fun _ : I => A) P).map (fun a i => if i ∈ S then a i else default) =
      (independent (X:=fun _ : I => A) Q).map (fun a i => if i ∈ S then a i else default) := by
  apply Law.extensional
  intro b
  let E (i : I) (x : A) := (if i ∈ S then x else default) = b i
  have eq (a : I → A) : (fun i => if i ∈ S then a i else default) = b ↔
      ∀ i ∈ univ, E i (a i) := by simp [funext_iff,E]
  rw [mass_map,mass_map]
  simp_rw [eq]
  rw [pr_independent (X:=fun _ : I => A) P univ E,pr_independent (X:=fun _ : I => A) Q univ E]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [same i hi]
  · simp [E,hi,Law.pr]

end Law

namespace Late

variable {n m : ℕ} {h : Fin n → ℕ} {A : Pattern n m} {i : Fin n}
  {j : Fin m} {T : Finset (Fin m)}

def strip (T : Finset (Fin m)) (a : Action h m) : Action h m :=
  fun i j => if j ∈ T then a i j else default

def mask (T : Finset (Fin m)) (z : Book h m) : Book h m :=
  translate (fun _ => strip T) z

@[simp] theorem masked (z : Book h m) (hj : j ∈ T) (i : Fin n) :
    mask T z i i j = z i i j := by simp [mask,translate,strip,hj]

theorem strip_emit (T : Finset (Fin m)) (f : Draw A h i) :
    strip T (emit A h i f) =
      emit A h i (fun x => if x ∈ univ.filter (fun j : ↥(holesAt A i) => j.val ∈ T)
        then f x else default) := by
  funext l j
  by_cases eq : l = i
  · subst l
    by_cases yes : j ∈ holesAt A i <;> simp [strip,emit,yes]
  · simp [strip,emit,eq]

namespace Stage

variable {C D : Stage n m} {d : Scheme n}

def agrees (C D : Stage n m) (T : Finset (Fin m)) :=
  C.A = D.A ∧ C.ρ = D.ρ ∧ ∀ j ∈ T, C.S j = D.S j

theorem agrees.row {z v : Book d.h m} (a : C.agrees D T)
    (past : ∀ j ∈ T, ∀ l, z l l j = v l l j)
    (i : Fin n) (V : Finset (Fin n)) :
    (C.row d z i V).map (strip T) = (D.row d v i V).map (strip T) := by
  rcases C with ⟨A,ρ,S⟩
  rcases D with ⟨A',ρ',S'⟩
  obtain ⟨rfl,rfl,same⟩ := a
  let B := univ.filter (fun j : ↥(holesAt A i) => j.val ∈ T)
  let C : Stage n m := ⟨A,ρ,S⟩
  let D : Stage n m := ⟨A,ρ,S'⟩
  have eq : ∀ x ∈ B, C.graph z i V x = D.graph v i V x := by
    intro x hx
    have hj := (mem_filter.mp hx).2
    rw [graph,graph,prior_agree (C:=C) (D:=D) rfl rfl (same x.val hj) (past _ hj)]
  have masked := Law.mask_independent B
    (fun x => sample (h:=d.h i) (d.pos i) (C.graph z i V x))
    (fun x => sample (h:=d.h i) (d.pos i) (D.graph v i V x))
    (fun x hx => by rw [eq x hx])
  have out := congrArg (fun P => Law.map P (emit A d.h i)) masked
  rw [Law.map_map,Law.map_map] at out
  unfold Stage.row
  rw [Law.map_map,Law.map_map]
  simp_rw [strip_emit]
  exact out

def maskedKernel (C : Stage n m) (d : Scheme n) (T : Finset (Fin m))
    (U : Fin n → Finset (Fin n)) : Kernel n (Action d.h m) :=
  fun t z => (C.kernel d U t z).map (strip T)

theorem agrees.law (a : C.agrees D T) (d : Scheme n) (U : Fin n → Finset (Fin n)) :
    (C.post d U).map (mask T) = law (D.maskedKernel d T U) := by
  apply transform
  intro z _ i
  rw [maskedKernel,kernel_at,kernel_at,row_take,row_take]
  exact a.row (fun j hj l => (masked z hj l).symm) i _

theorem agrees.post (a : C.agrees D T) (d : Scheme n) (U : Fin n → Finset (Fin n)) :
    (C.post d U).map (mask T) = (D.post d U).map (mask T) := by
  have self : D.agrees D T := ⟨rfl,rfl,fun _ _ => rfl⟩
  rw [a.law d U,self.law d U]

end Stage
end Late
end RotaPacking
