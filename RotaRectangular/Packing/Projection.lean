module

public import RotaRectangular.Packing.ReplayPost
public import RotaRectangular.Packing.MainGraph

/-! A local frame keeps only active entries of the selected columns.
On steps with no such entries it retains the allowed-token set, including
coin-test failures. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking

theorem Law.mass_inj {Ω X : Type*} [Fintype Ω] [Fintype X] (P : Law Ω) {f : Ω → X}
    (inj : Function.Injective f) (x : Ω) : (P.map f).w (f x) = P.w x := by
  rw [Law.mass_map,← P.pr_singleton x]
  exact P.pr_eq _ _ fun _ _ => inj.eq_iff

namespace Main.Local

variable {n m t : ℕ} {A : Pattern n m} {ρ : Ranks n m} {D T : Finset (Fin m)}
  {i : Fin n} {j : Fin m} {a : Log n m} {r : Frame n m} {L : Fin m → Finset (Fin n)}

def focus (A : Pattern n m) (T : Finset (Fin m)) : Pattern n m := fun i => A i ∩ T

def blank (m : ℕ) (U : Finset (Fin n)) : Frame n m := (U,true,fun _ => none)

def code (D : Finset (Fin m)) (f : ↥D → Fin n) : Frame n m :=
  extend D (univ,some f)

def see (D : Finset (Fin m)) (r : Frame n m) : Frame n m :=
  if D = ∅ then blank m r.1 else (univ,true,fun j => if j ∈ D then r.2.2 j else none)

def pass (D : Finset (Fin m)) (r : Frame n m) := D = ∅ ∨ r.2.1 = true

def project (A : Pattern n m) (T : Finset (Fin m)) (a : Log n m) : Log n m :=
  fun i => see (focus A T i) (a i)

theorem blank_inj : Function.Injective (blank (n:=n) m) :=
  fun _ _ e => congrArg Prod.fst e

@[simp] theorem code_at (D : Finset (Fin m)) (f : ↥D → Fin n) (j : ↥D) :
    (code D f).2.2 j.val = some (f j) := by simp [code,extend_at]

theorem code_inj (D : Finset (Fin m)) : Function.Injective (code (n:=n) D) := by
  intro f g eq
  funext j
  exact Option.some.inj (by rw [← code_at D f j,eq,code_at])

theorem see_at (r : Frame n m) (hj : j ∈ D) : (see D r).2.2 j = r.2.2 j := by
  have ne := (show D.Nonempty from ⟨j,hj⟩).ne_empty
  simp [see,hj,ne]

theorem see_off (r : Frame n m) (hj : j ∉ D) : (see D r).2.2 j = none := by
  by_cases empty : D = ∅ <;> simp [see,blank,empty,hj]

theorem see_eq (ne : D ≠ ∅) (r : Frame n m) (f : ↥D → Fin n) :
    see D r = code D f ↔ ∀ j : ↥D, r.2.2 j.val = some (f j) := by
  constructor
  · intro eq x
    rw [← see_at r x.property,eq,code_at]
  · intro ok
    refine Prod.ext (by simp [see,ne,code,extend]) (Prod.ext (by simp [see,ne,code,extend]) ?_)
    funext j
    by_cases e : j ∈ D
    · exact (see_at r e).trans ((ok ⟨j,e⟩).trans (code_at _ f ⟨j,e⟩).symm)
    · exact (see_off r e).trans (extend_off _ _ e).symm

theorem slice_iff (ne : D ≠ ∅) (f : ↥D → Fin n) (r : Frame n m) :
    Replay.slice (see D) (pass D) (code D f) r ↔ picks Subtype.val f r := by
  simp [Replay.slice,pass,ne,see_eq ne,picks]

theorem chosen (h : Sound A L r i) (hj : j ∈ T) :
    (see (focus A T i) r).2.2 j = r.2.2 j := by
  by_cases k : j ∈ A i
  · exact see_at _ (mem_inter.mpr ⟨k,hj⟩)
  · exact (see_off r (fun e => k (mem_inter.mp e).1)).trans (h.hole k).symm

theorem projected (h : Played ρ A a t) (hj : j ∈ T) :
    state ρ (project A T a) t j = state ρ a t j :=
  state_eq ρ _ fun i hi => chosen (h i hi) hj

theorem prefix_projected (h : Played ρ A a t) (hj : j ∈ T) :
    state ρ (Seq.take t (project A T a)) t j = state ρ (Seq.take t a) t j := by
  rw [state_take,state_take,projected h hj]

theorem degree_eq (A : Pattern n m) (t : ℕ) (hj : j ∈ T) :
    degree (focus A T) t j = degree A t j := by simp [degree,focus,hj]

end Main.Local
end RotaPacking
