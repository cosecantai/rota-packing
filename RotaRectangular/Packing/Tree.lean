module

public import RotaRectangular.Packing.Kernel
public import Mathlib.Data.Fintype.Perm

/-! Rooted spanning trees on a finite connected vertex set. Connectivity
is expressed by the existence of an edge across every proper cut. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Tree

variable {V I : Type*} [DecidableEq V] [DecidableEq I]
  {G : V → Finset V} {W A : Finset V} {v : V}

def Connected (G : V → Finset V) (W : Finset V) :=
  W.Nonempty ∧ ∀ A ⊆ W, A.Nonempty → A ≠ W →
    ∃ u ∈ A, ∃ v ∈ W \ A, v ∈ G u

def Rooted (r : I) (p : I → I) :=
  ∃ level : I → ℕ, ∀ i, i ≠ r → level (p i) < level i

def Linked (G : V → Finset V) (r : I) (p : I → I) (f : I → V) :=
  Function.Injective f ∧ Rooted r p ∧ ∀ i, i ≠ r → f i ∈ G (f (p i))

def PartialTree (G : V → Finset V) (A : Finset V) (v : V) (p : V → V) (l : V → ℕ) :=
  ∀ x ∈ A, x ≠ v → p x ∈ A ∧ x ∈ G (p x) ∧ l (p x) < l x

theorem extend (c : Connected G W) (sub : A ⊆ W) (root : v ∈ A)
    (haveTree : ∃ p l, PartialTree G A v p l) :
    ∃ p l, PartialTree G W v p l := by
  suffices aux : ∀ n, W.card ≤ n + A.card → ∃ p l, PartialTree G W v p l from aux W.card (by omega)
  intro n
  induction n generalizing A with
  | zero =>
    intro h
    have eq := eq_of_subset_of_card_le sub (by omega)
    exact eq ▸ haveTree
  | succ n ih =>
    intro h
    by_cases eq : A = W
    · exact eq ▸ haveTree
    obtain ⟨u,hu,x,hx,e⟩ := c.2 A sub ⟨v,root⟩ eq
    obtain ⟨xw,xa⟩ := mem_sdiff.mp hx
    apply ih (A := insert x A) (insert_subset xw sub) (mem_insert_of_mem root)
    · obtain ⟨p,l,t⟩ := haveTree
      refine ⟨Function.update p x u,Function.update l x (l u + 1),?_⟩
      intro y hy ne
      rcases mem_insert.mp hy with rfl | hy
      · have ux : u ≠ y := by rintro rfl; contradiction
        simp [ux,hu,e]
      · obtain ⟨hp,he,hl⟩ := t y hy ne
        have yx : y ≠ x := by rintro rfl; contradiction
        have px : p y ≠ x := by rintro rfl; contradiction
        simp [yx,px,hp,he,hl]
    · rw [card_insert_of_notMem xa]; omega

theorem Connected.spanning (c : Connected G W) :
    ∃ r ∈ W, ∃ p l, PartialTree G W r p l := by
  obtain ⟨r,hr⟩ := c.1
  exact ⟨r,hr,extend c (singleton_subset_iff.mpr hr) (mem_singleton_self _)
    ⟨id,fun _ => 0,by simp [PartialTree]⟩⟩

variable [Fintype I]

omit [DecidableEq I] in
theorem Connected.labels (c : Connected G W) (f : I → V) (inj : Function.Injective f)
    (onto : univ.image f = W) :
    ∃ (r : I) (p : I → I), Linked G r p f := by
  obtain ⟨v,hv,q,l,t⟩ := c.spanning
  obtain ⟨r,_,rfl⟩ := mem_image.mp (onto.symm ▸ hv : v ∈ univ.image f)
  have step (i : I) : ∃ j : I, i ≠ r → f i ∈ G (f j) ∧ l (f j) < l (f i) := by
    by_cases ne : i = r
    · exact ⟨r,by simp [ne]⟩
    have hi : f i ∈ W := onto ▸ mem_image_of_mem f (mem_univ i)
    obtain ⟨h,e,b⟩ := t _ hi (fun he => ne (inj he))
    rw [← onto] at h
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact ⟨j,fun _ => by rw [hj]; exact ⟨e,b⟩⟩
  choose p hp using step
  exact ⟨r,p,inj,⟨fun i => l (f i),fun i ne => (hp i ne).2⟩,fun i ne => (hp i ne).1⟩

omit [DecidableEq I] in
theorem count_labels {k : ℕ} (size : W.card = k) :
    ∃ F : Equiv.Perm (Fin k) → (Fin k → V), Function.Injective F ∧
      ∀ u, Function.Injective (F u) ∧ univ.image (F u) = W := by
  let e : Fin k ≃ ↥W := Fintype.equivOfCardEq (by simp [size])
  let F (u : Equiv.Perm (Fin k)) (i : Fin k) : V := e (u i)
  refine ⟨F,?_,fun u => ⟨fun i j h => u.injective (e.injective (Subtype.ext h)),?_⟩⟩
  · intro u v h
    apply Equiv.ext
    intro i
    exact e.injective (Subtype.ext (congrFun h i))
  · ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e (u i)).property
    · intro hx
      refine mem_image.mpr ⟨u.symm (e.symm ⟨x,hx⟩),mem_univ _,?_⟩
      simp [F]

end RotaPacking.Tree
