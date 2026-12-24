module

public import RotaRectangular.Packing.MainSuccess

/-! The unused tokens of a row and an indexing fixed immediately after
the row is played. Off the successful event the index map is still an
injection of the same size. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking.Main

variable {n m : ℕ} {A : Pattern n m} {D : Finset (Fin m)} {i : Fin n}
  {a : Log n m} {r : Frame n m} {L : Fin m → Finset (Fin n)}

def free (r : Frame n m) := univ.filter (fun y => ∀ j, r.2.2 j ≠ some y)

@[simp] theorem mem_free (r : Frame n m) (y : Fin n) :
    y ∈ free r ↔ ∀ j, r.2.2 j ≠ some y := by simp [free]

theorem free_extend (D : Finset (Fin m)) (U : Finset (Fin n)) (g : ↥D → Fin n) :
    free (extend D (U,some g)) = unused univ g := by
  ext y
  simp only [mem_free,unused,mem_sdiff,mem_univ,true_and,mem_image,not_exists]
  constructor
  · intro h j eq
    exact h j.val (by simp [extend_at,eq])
  · intro h j
    by_cases e : j ∈ D
    · simpa [extend,e] using h ⟨j,e⟩
    · simp [extend,e]

def slots (A : Pattern n m) (i : Fin n) := n - (A i).card

theorem Sound.decode (h : Sound A L r i) :
    ∃ g : ↥(A i) → Fin n, Function.Injective g ∧ r = extend (A i) (r.1,some g) := by
  choose g hg using fun j : ↥(A i) =>
    Option.isSome_iff_exists.mp ((h.full j.val).mpr j.property)
  have inj : Function.Injective g := by
    intro x y eq
    have he := hg x
    rw [eq] at he
    exact Subtype.ext (h.inj x.val y.val _ he (hg y))
  refine ⟨g,inj,Prod.ext rfl (Prod.ext h.success ?_)⟩
  funext j
  by_cases yes : j ∈ A i
  · simpa [extend,yes] using hg ⟨j,yes⟩
  · rw [extend_off _ _ yes]
    cases e : r.2.2 j with
    | none => rfl
    | some _ => exact (yes ((h.full j).mp (by simp [e]))).elim

theorem Sound.free_size (h : Sound A L r i) : (free r).card = slots A i := by
  obtain ⟨g,inj,eq⟩ := h.decode
  rw [eq,free_extend,unused,card_sdiff_of_subset (subset_univ _),
    card_image_of_injective _ inj,card_univ,card_univ,Fintype.card_fin,Fintype.card_coe]
  rfl

theorem Sound.hole {j : Fin m} (h : Sound A L r i) (off : j ∉ A i) : r.2.2 j = none := by
  obtain ⟨g,_,eq⟩ := h.decode
  rw [eq,extend_off _ _ off]

def index (A : Pattern n m) (i : Fin n) (a : Log n m) : Fin (slots A i) → Fin n :=
  if h : (free (a i)).card = slots A i then (free (a i)).orderEmbOfFin h
  else fun x => ⟨x.val,x.isLt.trans_le (Nat.sub_le _ _)⟩

theorem index_inj (A : Pattern n m) (i : Fin n) (a : Log n m) :
    Function.Injective (index A i a) := by
  unfold index
  split
  · next h => exact ((free (a i)).orderEmbOfFin h).injective
  · exact fun _ _ e => Fin.ext (congrArg (fun y : Fin n => y.val) e)

theorem index_frozen (A : Pattern n m) (i : Fin n) :
    Frozen (i.val+1) (index A i) := by
  intro a t ht
  have e : Seq.take t a i = a i := by simp [Seq.take,show i.val < t from ht]
  unfold index
  simp only [e]

theorem index_all (h : Sound A L (a i) i) :
    univ.image (index A i a) = free (a i) := by
  unfold index
  rw [dite_eq_left h.free_size]
  ext y
  simp

theorem index_sum (h : Sound A L (a i) i) (f : Fin n → ℝ) :
    ∑ x, f (index A i a x) = ∑ y ∈ free (a i), f y := by
  rw [← index_all h,sum_image (index_inj _ _ _).injOn]

theorem avoids {ρ : Ranks n m} (a : Log n m)
    (j : Fin m) (i : Fin n) {y : Fin n} (mem : y ∈ free (a i)) :
    (i,y) ∉ (state ρ a n j).used := fun h =>
  (mem_free _ _).mp mem j ((used ..).mp h).2

end RotaPacking.Main
