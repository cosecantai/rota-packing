module

public import RotaRectangular.Packing.Robust

/-! The finite graph output of the main stage. The edge set here is the
entire main list. Intersecting it with the free tokens and deleting any
subsequent proposal losses gives the graph used for Hall. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound

namespace RotaPacking.Main

variable {n m : ℕ} {p : Run n m} {a : Log n m} {i : Fin n}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {r : ℝ}

structure Heights (A : Pattern n m) (r : ℝ) : Prop where
  pos : 0 < r
  width : m < n
  low : ∀ j, 999/1000*r ≤ degree A n j
  high : ∀ j, (degree A n j:ℝ) ≤ 1001/1000*r

theorem fewer {A : Pattern n m} (h : m < n) (i : Fin n) :
    (holesAt A i).card < slots A i := by
  have eq : (holesAt A i).card + (A i).card = m := by simp [holesAt,card_compl_add_card]
  unfold slots
  omega

theorem slack_size {A : Pattern n m} (h : m ≤ n) (i : Fin n) :
    slack A i = (n:ℝ)⁻¹ * slots A i := by
  have le : (A i).card ≤ n := (card_le_univ _).trans (by simpa using h)
  have pos : 0 < (n:ℝ) := by exact_mod_cast i.isLt.pos
  rw [slack,fraction,slots,Nat.cast_sub le,inv_mul_eq_div]
  field_simp

namespace Run

def mainLists (p : Run n m) (i : Fin n) (a : Log n m) (x : ↥(holesAt p.A i)) :=
  (p.board a n x.val).live i

def normalized (p : Run n m) (i : Fin n) (a : Log n m) :=
  (value (p.board a n) i).submatrix (holeCol p.A i) id

def weighted (p : Run n m) (i : Fin n) (a : Log n m) (r : ℝ) :=
  Bipartite.Weighted (p.normalized i a) (p.mainLists i a) (free (a i))
    r (n:ℝ)⁻¹ (density p.A i) (slack p.A i)

theorem Success.free_card (h : p.Success a) (i : Fin n) :
    (free (a i)).card = slots p.A i := (h.sound i).free_size

theorem Success.share_sum (h : p.Success a) (i : Fin n) (x : ↥(holesAt p.A i)) :
    p.share i x.val a n = ∑ y ∈ free (a i), p.normalized i a x y :=
  index_sum (h.sound i) (fun y => p.normalized i a x y)

theorem Near.cut (u : p.Near i a) (h : p.Success a)
    (S : Finset ↥(holesAt p.A i)) (Z : Finset (Fin n)) (sub : Z ⊆ free (a i)) :
    ∑ x ∈ S, ∑ y ∈ Z, p.normalized i a x y ≤
      (n:ℝ)⁻¹*S.card*Z.card + 1/1000 * Real.sqrt (density p.A i * slack p.A i) *
        Real.sqrt ((S.card:ℝ)*Z.card) := by
  have small : 2*precision ≤ 1/1000 := by unfold precision; norm_num
  have allowed : Z ⊆ univ.image (index p.A i a) := by rw [index_all (h.sound i)]; exact sub
  have n : 0 ≤ 2*precision*mixSize p.A i :=
    mul_nonneg (mul_nonneg (by norm_num) precision_pos.le) (Real.sqrt_nonneg _)
  refine (Norm.reindex (p.normalized i a) (index_inj p.A i a) u.mix n S Z allowed).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) _

end Run

theorem Calibrated.weighted (w : Calibrated p q P) (height : Heights p.A r)
    (big : 1 ≤ slack p.A i*r) (h : p.Success a) (u : p.Near i a) :
    p.weighted i a r := by
  have nz : 0 < (n:ℝ) := by exact_mod_cast i.isLt.pos
  refine ⟨height.pos,by positivity,by simp [density,fraction,div_eq_mul_inv,mul_comm],
    by rw [h.free_card,slack_size height.width.le],big,?_,?_,?_,?_,u.cut h⟩
  · rw [h.free_card,Fintype.card_coe]
    exact fewer height.width i
  · intro x y
    let j := x.val
    have v := h.played.valid w.rows j
    have lo := height.low j
    have hi := height.high j
    have d : 0 < (degree p.A n j:ℝ) := lt_of_lt_of_le
      (mul_pos (by norm_num) height.pos) lo
    change 999/1000*r * value (p.board a n) i j y ≤ bit (y ∈ (p.board a n j).live i) ∧
      bit (y ∈ (p.board a n j).live i) ≤ 1001/1000*r * value (p.board a n) i j y
    have sz : ((p.board a n j).live i).card = degree p.A n j := v.size i
    by_cases yes : y ∈ (p.board a n j).live i
    · simp only [value,weights,of_apply,yes,bit_yes,one_mul,sz]
      rw [← div_eq_mul_inv,div_le_iff₀ d,← div_eq_mul_inv,le_div_iff₀ d,one_mul]
      exact ⟨lo,hi⟩
    · simp [value,weights,yes]
  · intro x
    rw [← h.share_sum]
    have nt := sub_nonneg.mpr (fraction_le height.width.le (p.A i))
    refine (u.left _ x.property).trans ?_
    change 0 ≤ slack p.A i at nt
    unfold precision
    linarith
  · intro y
    refine (u.right y).trans ?_
    unfold precision density
    linarith [fraction_nn n (holesAt p.A i)]

end RotaPacking.Main
