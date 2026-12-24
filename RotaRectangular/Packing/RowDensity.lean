module

public import RotaRectangular.Packing.LargeHall

/-! The two deterministic cut estimates from degree control and P17.
Here d = D, the predicted degree of a left vertex, and q = r/n. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Bipartite

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {G : X → Finset Y} {U : Finset Y} {h s k : ℕ} {d q : ℝ}

def degree (G : X → Finset Y) (y : Y) := (univ.filter fun x => y ∈ G x).card

structure Regular (G : X → Finset Y) (U : Finset Y) (q d : ℝ) : Prop where
  pos : 0 < q
  scale : d = q * U.card
  big : 1 ≤ d
  fewer : Fintype.card X < U.card
  allowed : ∀ x, G x ⊆ U
  minL : ∀ x, 99/100 * d ≤ (G x).card
  maxL : ∀ x, ((G x).card : ℝ) ≤ 101/100 * d
  minR : ∀ y ∈ U, 99/100 * (q * Fintype.card X) ≤ degree G y
  maxR : ∀ y, (degree G y : ℝ) ≤ 101/100 * (q * Fintype.card X)
  upper : ∀ S Z, Z ⊆ U → edges G S Z ≤ q * S.card * Z.card +
    1/100 * Real.sqrt (d * (q * Fintype.card X) * S.card * Z.card)

omit [Fintype Y] [DecidableEq X] in
theorem edges_all (G : X → Finset Y) (Z : Finset Y) :
    edges G univ Z = ∑ y ∈ Z, (degree G y : ℝ) := by
  unfold edges
  simp_rw [inter_comm _ Z,← bit_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have eq : (∑ x, bit (y ∈ G x)) = ∑ x, if y ∈ G x then (1:ℝ) else 0 :=
    sum_congr rfl fun x _ => by by_cases he : y ∈ G x <;> simp [he]
  rw [eq,sum_boole]
  rfl

namespace Regular

variable (r : Regular G U q d)
include r

omit [Fintype Y] [DecidableEq X] in
theorem positive : 0 < d := by linarith [r.big]

omit [Fintype Y] [DecidableEq X] in
theorem right_le : q * Fintype.card X ≤ d := by
  rw [r.scale]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r.fewer.le) r.pos.le

omit [Fintype Y] [DecidableEq X] in
theorem norm_cost (a b c : ℕ) (ac : a ≤ c) (bc : b ≤ c) :
    Real.sqrt (d * (q * Fintype.card X) * a * b) ≤ d * c := by
  have dp := r.positive
  have qp := r.pos
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ d * d * (c:ℝ) * c := by
      have := r.right_le
      gcongr
    _ = _ := by ring

omit [Fintype Y] [DecidableEq X] in
theorem bound : ∃ Δ : ℕ, 0 < Δ ∧ (Δ:ℝ) ≤ 3*d ∧ ∀ v, (adj G v).card ≤ Δ := by
  let Δ := ⌈101/100*d⌉₊
  have ge : 101/100*d ≤ (Δ:ℝ) := Nat.le_ceil _
  have p := r.positive
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 101/100*d)
  refine ⟨Δ,by exact_mod_cast (show (0:ℝ) < Δ by linarith),by unfold Δ; linarith [r.big],
    adj_bound (fun x => Nat.cast_le.mp ((r.maxL x).trans ge)) ?_⟩
  intro y
  exact Nat.cast_le.mp ((r.maxR y).trans (by linarith [r.right_le]))

omit [Fintype Y] [DecidableEq X] in
theorem small (size : 3*s ≤ 2*U.card) : smallDensity G s d := by
  intro S hs Z hz
  have zle : Z.card ≤ s := by omega
  have qle : q * Z.card ≤ 2/3 * d := by
    have e : 3*(Z.card:ℝ) ≤ 2*U.card := by exact_mod_cast (show 3*Z.card ≤ 2*U.card by omega)
    rw [r.scale]
    linarith [mul_le_mul_of_nonneg_left e r.pos.le]
  have edge : edges G S Z = edges G S (Z ∩ U) := by
    apply sum_congr rfl
    intro x _
    rw [inter_comm Z U,← inter_assoc,inter_eq_left.mpr (r.allowed x)]
  rw [edge]
  refine (r.upper _ _ inter_subset_right).trans ?_
  have zsub := card_le_card (show Z ∩ U ⊆ Z from inter_subset_left)
  have e := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr zsub) r.pos.le
  have root := r.norm_cost S.card (Z ∩ U).card s hs.le (zsub.trans zle)
  rw [hs] at root ⊢
  linarith [mul_le_mul_of_nonneg_right (e.trans qle) (Nat.cast_nonneg (α:=ℝ) s),
    mul_nonneg r.positive.le (Nat.cast_nonneg (α:=ℝ) s)]

omit [Fintype Y] [DecidableEq X] in
theorem total_right (Z : Finset Y) (sub : Z ⊆ U) :
    99/100 * (q * Fintype.card X) * Z.card ≤ edges G univ Z := by
  rw [edges_all]
  simpa [mul_comm] using sum_le_sum (s:=Z) (fun y hy => r.minR y (sub hy))

omit [Fintype Y] in
theorem large (size : 2*U.card < 3*s) (ks : k+s = U.card+1) :
    largeDensity G U s k (101/100 * d) := by
  intro S hs Z sub hz
  let A := univ \ S
  have a : A.card = Fintype.card X - s := by simp [A,card_sdiff_of_subset,hs]
  have u := card_le_univ S
  have few := r.fewer
  have a1 : (3:ℝ) * A.card ≤ Fintype.card X :=
    by exact_mod_cast (show 3*A.card ≤ Fintype.card X by omega)
  have u1 : 2 * (U.card:ℝ) ≤ 3 * Fintype.card X :=
    by exact_mod_cast (show 2*U.card ≤ 3*Fintype.card X by omega)
  have e : 2 * d ≤ 3 * (q * Fintype.card X) := by
    rw [r.scale]
    linarith [mul_le_mul_of_nonneg_left u1 r.pos.le]
  have l : 3 * (q * A.card) ≤ q * Fintype.card X := by
    linarith [mul_le_mul_of_nonneg_left a1 r.pos.le]
  have root := r.norm_cost A.card Z.card k (by omega) hz.le
  have up := r.upper A Z sub
  have lo := r.total_right Z sub
  have add : edges G univ Z = edges G A Z + edges G S Z :=
    (sum_sdiff (subset_univ S)).symm
  rw [hz] at root up lo
  have nk := Nat.cast_nonneg (α:=ℝ) k
  linarith [mul_le_mul_of_nonneg_right e nk,mul_le_mul_of_nonneg_right l nk,
    mul_nonneg r.positive.le nk]

end Regular
end RotaPacking.Bipartite
