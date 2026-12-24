module

public import RotaRectangular.Packing.WeightsGraph

/-! The Hall input survives a small loss of edges at each vertex.
No restrictions are needed on how the loss sets were chosen. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Bipartite

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  {G H : X → Finset Y} {U : Finset Y} {r J α τ : ℝ} {V : Matrix X Y ℝ}

def lost (G H : X → Finset Y) (y : Y) := univ.filter fun x => y ∈ G x ∧ y ∉ H x

omit [Fintype Y] in
theorem Weighted.regular (w : Weighted V G U r J α τ)
    (sub : ∀ x, H x ⊆ G x ∩ U)
    (left : ∀ x, (((G x ∩ U) \ H x).card:ℝ) ≤ τ*r/1000)
    (right : ∀ y ∈ U, ((lost G H y).card:ℝ) ≤ α*r/1000) :
    Regular H U (r*J) (τ*r) := by
  classical
  have nn := mul_nonneg w.nonneg.1 w.rank.le
  have nt := mul_nonneg w.nonneg.2 w.rank.le
  have eq : r*J * Fintype.card X = α*r := by rw [w.size]; ring
  refine ⟨mul_pos w.rank w.base,by rw [w.allowed]; ring,w.big,w.fewer,
    fun x => (sub x).trans inter_subset_right,?_,?_,?_,?_,?_⟩
  · intro x
    have sum : (((G x ∩ U) \ H x).card:ℝ) + (H x).card = (G x ∩ U).card := by
      exact_mod_cast card_sdiff_add_card_eq_card (sub x)
    linarith [(w.left_size x).1,left x]
  · intro x
    have le := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sub x))
    linarith [(w.left_size x).2]
  · intro y hy
    let T := univ.filter (fun x => y ∈ G x)
    let S := univ.filter (fun x => y ∈ H x)
    have le : S ⊆ T := fun x hx => mem_filter.mpr ⟨mem_univ _,
      (mem_inter.mp (sub x (mem_filter.mp hx).2)).1⟩
    have de : lost G H y = T \ S := by ext; simp [lost,T,S]
    have sum : ((lost G H y).card:ℝ) + (degree H y:ℝ) = degree G y := by
      rw [de]
      exact_mod_cast card_sdiff_add_card_eq_card le
    rw [eq]
    linarith [(w.right_size y).1,right y hy]
  · intro y
    rw [eq]
    have le : (degree H y:ℝ) ≤ degree G y := by
      apply Nat.cast_le.mpr
      exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,
        (mem_inter.mp (sub x (mem_filter.mp hx).2)).1⟩
    linarith [(w.right_size y).2]
  · intro S Z sz
    refine le_trans ?_ (w.cut_upper S Z sz)
    exact sum_le_sum fun x _ => Nat.cast_le.mpr (card_le_card
      (inter_subset_inter_right ((sub x).trans inter_subset_left)))

end RotaPacking.Bipartite
