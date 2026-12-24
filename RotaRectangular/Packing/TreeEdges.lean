module

public import RotaRectangular.Packing.Deficient
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Recover the required sampled edges of one labelled bipartite tree,
including the exact number of different unordered edges. -/

@[expose] public section
noncomputable section
open Finset Sum

namespace RotaPacking.Bipartite

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype X] {k : ℕ}
  {G : X → Finset Y} {r i j : Fin k} {p : Fin k → Fin k} {f : Fin k → X ⊕ Y}
  {x : X} {y : Y}

def left (f : Fin k → X ⊕ Y) := (univ.image f).toLeft
def right (f : Fin k → X ⊕ Y) := (univ.image f).toRight

def across (f : Fin k → X ⊕ Y) (p : Fin k → Fin k) (i : Fin k) (x : X) (y : Y) :=
  (f i = inl x ∧ f (p i) = inr y) ∨ (f i = inr y ∧ f (p i) = inl x)

def required (r : Fin k) (p : Fin k → Fin k) (f : Fin k → X ⊕ Y) (x : X) : Finset Y := by
  classical
  exact (right f).filter fun y => ∃ i ≠ r, across f p i x y

omit [Fintype X] in
theorem mem_required :
    y ∈ required r p f x ↔ y ∈ right f ∧ ∃ i ≠ r, across f p i x y := by
  classical
  simp only [required,mem_filter]

omit [Fintype X] in
theorem across_sides (h : across f p i x y) : x ∈ left f ∧ y ∈ right f := by
  rw [left,right,mem_toLeft,mem_toRight,mem_image,mem_image]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨⟨i,mem_univ _,a⟩,⟨p i,mem_univ _,b⟩⟩
  · exact ⟨⟨p i,mem_univ _,b⟩,⟨i,mem_univ _,a⟩⟩

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem across_unique {u : X} {v : Y} (a : across f p i x y) (b : across f p i u v) :
    x = u ∧ y = v := by
  rcases a with ⟨he,hp⟩|⟨he,hp⟩ <;> simp [across,he,hp,and_comm] at b <;> exact b

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem across_indices (inj : Function.Injective f) (rt : Tree.Rooted r p)
    (ni : i ≠ r) (nj : j ≠ r) (a : across f p i x y) (b : across f p j x y) : i = j := by
  have impossible (first : f i = f (p j)) (second : f (p i) = f j) : False := by
    obtain ⟨l,dec⟩ := rt
    have hi := dec i ni
    rw [inj second,inj first] at hi
    exact (dec j nj).not_ge hi.le
  rcases a with ⟨a,b'⟩|⟨a,b'⟩ <;> rcases b with ⟨c,e⟩|⟨c,e⟩
  · exact inj (a.trans c.symm)
  · exact (impossible (a.trans e.symm) (b'.trans c.symm)).elim
  · exact (impossible (a.trans e.symm) (b'.trans c.symm)).elim
  · exact inj (a.trans c.symm)

omit [DecidableEq X] in
theorem across_exists (h : Tree.Linked (adj G) r p f) (ne : i ≠ r) :
    ∃ e : Σ _x : X, Y, across f p i e.1 e.2 := by
  have edge := h.2.2 i ne
  cases u : f i <;> cases v : f (p i) <;> simp [u,v] at edge
  · rename_i x y
    exact ⟨⟨x,y⟩,Or.inl ⟨u,v⟩⟩
  · rename_i y x
    exact ⟨⟨x,y⟩,Or.inr ⟨u,v⟩⟩

theorem required_sub (h : Tree.Linked (adj G) r p f) (x : X) : required r p f x ⊆ G x := by
  intro y hy
  obtain ⟨_,i,ne,a⟩ := mem_required.mp hy
  have edge := h.2.2 i ne
  rcases a with ⟨u,v⟩|⟨u,v⟩ <;> simpa [u,v] using edge

theorem required_card (h : Tree.Linked (adj G) r p f) :
    (∑ x ∈ left f, (required r p f x).card) = k - 1 := by
  let I := univ.erase r
  have sz : I.card = k - 1 := by simp [I]
  have lab (i : Fin k) (hi : i ∈ I) : ∃ e : Σ _x : X, Y, across f p i e.1 e.2 :=
    across_exists h (mem_erase.mp hi).1
  choose F spec using lab
  rw [← card_sigma (σ := fun _ : X => Y),← sz]
  symm
  apply card_bij F
  · intro i hi
    have ok := spec i hi
    obtain ⟨l,u⟩ := across_sides ok
    exact mem_sigma.mpr ⟨l,mem_required.mpr ⟨u,i,(mem_erase.mp hi).1,ok⟩⟩
  · intro i hi j hj he
    have q := spec i hi
    rw [he] at q
    exact across_indices h.1 h.2.1 (mem_erase.mp hi).1 (mem_erase.mp hj).1 q (spec j hj)
  · rintro ⟨x,y⟩ he
    obtain ⟨_,i,ne,a⟩ := mem_required.mp (mem_sigma.mp he).2
    have hi : i ∈ I := mem_erase.mpr ⟨ne,mem_univ _⟩
    obtain ⟨eq,ey⟩ := across_unique (spec i hi) a
    exact ⟨i,hi,Sigma.ext eq (heq_of_eq ey)⟩

end RotaPacking.Bipartite
