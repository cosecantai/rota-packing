module

public import RotaRectangular.Packing.PairTail
public import RotaRectangular.Packing.RowHall

/-! Small dense subgraphs. Enumerate the columns, the common token set,
and one eight-element subset at each column, before exposing any paths. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Main.Local

variable {n m k t l : ℕ} {p : Run n m} {r : ℝ}
  {T : Finset (Fin m)} {Z : Finset (Fin n)}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}

abbrev witnesses (T : Finset (Fin m)) (Z : Finset (Fin n)) :=
  ↥T → ↥(Z.powersetCard 8)

def forced (T : Finset (Fin m)) (Z : Finset (Fin n)) (f : witnesses T Z) (j : Fin m) :=
  if h : j ∈ T then (f ⟨j,h⟩).val else ∅

def dense (p : Run n m) (o : Fin n) (T : Finset (Fin m)) (Z : Finset (Fin n)) (a : Log n m) :=
  p.Success a ∧ ∀ j ∈ T, 8 ≤ ((p.board a n j).live o ∩ Z).card

def denseSize (p : Run n m) (o : Fin n) (l : ℕ) (a : Log n m) :=
  ∃ T Z, T.card = l ∧ Z.card = l-1 ∧ dense p o T Z a

def sparseCost (n l : ℕ) (r z : ℝ) :=
  (n:ℝ)^(2*l) * (l:ℝ)^(8*l) * (4 * (2*r/n)^(8*l) + Real.exp (-(z^3)/2))

theorem forced_card (f : witnesses T Z) (j : Fin m) :
    (forced T Z f j).card = if j ∈ T then 8 else 0 := by
  by_cases yes : j ∈ T
  · simpa [forced,yes] using (mem_powersetCard.mp (f ⟨j,yes⟩).property).2
  · simp [forced,yes]

theorem cover_dense {a : Log n m} {o : Fin n} (h : dense p o T Z a) :
    ∃ f : witnesses T Z, p.Success a ∧ final p o (forced T Z f) a := by
  have supply (j : ↥T) : ∃ S : ↥(Z.powersetCard 8), S.val ⊆ (p.board a n j.val).live o := by
    obtain ⟨S,sub,eq⟩ := exists_subset_card_eq (h.2 j.val j.property)
    exact ⟨⟨S,mem_powersetCard.mpr ⟨sub.trans inter_subset_right,eq⟩⟩,
      sub.trans inter_subset_left⟩
  choose f sub using supply
  refine ⟨f,h.1,fun j => ?_⟩
  by_cases yes : j ∈ T
  · simpa [forced,yes] using sub ⟨j,yes⟩
  · simp [forced,yes]

variable (w : Calibrated p q P) (s : Scale p q k δ)
  (height : Heights p.A r) (cost : costSmall p k)
include w s height cost

theorem dense_tail (o : Fin n) (short : T.card ≤ k) (eight : 8 ≤ k) :
    p.P.pr (dense p o T Z) ≤
      (Z.card:ℝ)^(8*T.card) * (4 * (2*r/n)^(8*T.card) + Real.exp (-(p.z^3)/2)) := by
  let F (f : witnesses T Z) (a : Log n m) := p.Success a ∧ final p o (forced T Z f) a
  have cover (a : Log n m) (h : dense p o T Z a) : ∃ f ∈ univ, F f a := by
    obtain ⟨f,hf⟩ := cover_dense h
    exact ⟨f,mem_univ _,hf⟩
  have each (f : witnesses T Z) (_ : f ∈ univ) :
      p.P.pr (F f) ≤ 4 * (2*r/n)^(8*T.card) + Real.exp (-(p.z^3)/2) := by
    have eq : ∑ j, (forced T Z f j).card = 8*T.card := by
      simp [forced_card,mul_comm]
    rw [← eq]
    exact actual w s short height cost o (fun j no => by simp [forced,no])
      (fun j => by rw [forced_card]; split <;> omega)
  refine (p.P.union_bound _ _ cover).trans ((sum_le_sum each).trans ?_)
  simp only [sum_const,nsmul_eq_mul,card_univ,witnesses,Fintype.card_fun,
    Fintype.card_coe,card_powersetCard]
  have rp := height.pos
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_mul]
  exact_mod_cast Nat.pow_le_pow_left (Nat.choose_le_pow Z.card 8) T.card

theorem dense_size_tail (o : Fin n) (short : l ≤ k) (eight : 8 ≤ l) :
    p.P.pr (denseSize p o l) ≤ sparseCost n l r p.z := by
  let L := (univ : Finset (Fin m)).powersetCard l
  let R := (univ : Finset (Fin n)).powersetCard (l-1)
  let E (v : Finset (Fin m) × Finset (Fin n)) := dense p o v.1 v.2
  have cover (a : Log n m) (h : denseSize p o l a) : ∃ v ∈ L ×ˢ R, E v a := by
    obtain ⟨T,Z,ht,hz,yes⟩ := h
    exact ⟨(T,Z),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ht⟩,
      mem_powersetCard.mpr ⟨subset_univ _,hz⟩⟩,yes⟩
  have rp := height.pos
  have each (v : Finset (Fin m) × Finset (Fin n)) (hv : v ∈ L ×ˢ R) :
      p.P.pr (E v) ≤
        (l:ℝ)^(8*l) * (4 * (2*r/n)^(8*l) + Real.exp (-(p.z^3)/2)) := by
    obtain ⟨ht,hz⟩ := mem_product.mp hv
    have eq := (mem_powersetCard.mp ht).2
    have eq' := (mem_powersetCard.mp hz).2
    refine (dense_tail w s height cost o (T:=v.1) (Z:=v.2) (by omega) (by omega)).trans ?_
    rw [eq,eq']
    gcongr
    omega
  refine (p.P.union_bound _ _ cover).trans ((sum_le_sum each).trans ?_)
  simp only [sum_const,nsmul_eq_mul,card_product,L,R,card_powersetCard,card_univ,
    Fintype.card_fin,sparseCost,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [two_mul,pow_add]
  have left := (Nat.choose_le_pow m l).trans (Nat.pow_le_pow_left height.width.le l)
  have right := (Nat.choose_le_pow n (l-1)).trans
    (Nat.pow_le_pow_right o.isLt.pos (show l-1 ≤ l by omega))
  exact_mod_cast Nat.mul_le_mul left right

theorem sparse_tail (o : Fin n) (short : t ≤ k) :
    p.P.pr (fun a => p.Success a ∧ ¬ Bipartite.Sparse (p.mainLists o a) t) ≤
      ∑ l ∈ Icc 9 t, sparseCost n l r p.z := by
  refine (p.P.union_bound (Icc 9 t) (denseSize p o) ?_).trans
    (sum_le_sum fun l hl => dense_size_tail w s height cost o ((mem_Icc.mp hl).2.trans short)
      (by have := (mem_Icc.mp hl).1; omega))
  rintro a ⟨ok,fail⟩
  unfold Bipartite.Sparse at fail
  push Not at fail
  obtain ⟨S,lo,hi,Z,hz,bad⟩ := fail
  refine ⟨S.card,mem_Icc.mpr ⟨lo,hi⟩,S.image Subtype.val,Z,
    card_image_of_injective _ Subtype.val_injective,by omega,ok,?_⟩
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact bad x hx

end RotaPacking.Main.Local
