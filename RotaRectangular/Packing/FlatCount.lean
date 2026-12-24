module

public import RotaRectangular.Packing.Span

/-! Encoding the large tests of Section 10.1 by one minimizing
row, the omitted rows, omissions in that basis, and a completion.
The number of free choices scales with the outside count b. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I : Type*} [DecidableEq E] [Fintype E] [DecidableEq I] [Fintype I]
  {ρ : Finset E → ℕ} {L : I → Finset E} {D : Finset E}
  {R cut b : ℕ} {S : Finset I} {F : Finset E}

/-- The original live bases of the early holes in a single column. -/
structure LiveFamily (ρ : Finset E → ℕ) (D : Finset E) (R : ℕ)
    (L : I → Finset E) : Prop where
  law : RankLaw ρ
  sep : Separated L
  sub : ∀ i, L i ⊆ D
  size : ∀ i, (L i).card = R
  rank : ∀ i, ρ (L i) = R

structure LargeTest (ρ : Finset E → ℕ) (D : Finset E) (R cut : ℕ)
    (L : I → Finset E) (S : Finset I) (F : Finset E) (b : ℕ) : Prop where
  big : cut < S.card
  flat : RelFlat ρ D F
  deficient : Fintype.card I < S.card + (R - ρ F)
  least : ∀ i ∈ S, b ≤ (L i \ F).card
  attains : ∃ i ∈ S, (L i \ F).card = b

omit [DecidableEq I] [Fintype E] in
theorem LiveFamily.between (h : LiveFamily ρ D R L)
    (q : LargeTest ρ D R cut L S F b) :
    0 < b ∧ b ≤ R ∧ R - ρ F ≤ b := by
  obtain ⟨i,_,eq⟩ := q.attains
  have row : ρ (L i) = (L i).card := (h.rank i).trans (h.size i).symm
  have le : ρ (L i ∩ F) ≤ ρ F := h.law.mono inter_subset_right
  rw [indep_subset h.law row inter_subset_left] at le
  have := q.deficient
  have := card_le_univ S
  have := card_sdiff_add_card_inter (L i) F
  have := h.size i
  omega

omit [DecidableEq I] [Fintype E] in
theorem LiveFamily.outside (h : LiveFamily ρ D R L)
    (q : LargeTest ρ D R cut L S F b) : S.card * b ≤ (S.biUnion L \ F).card := by
  rw [← h.sep.sum_outside]
  exact (show S.card * b = ∑ _i ∈ S, b by simp).trans_le (sum_le_sum q.least)

omit [DecidableEq I] [Fintype E] in
theorem LiveFamily.test (h : LiveFamily ρ D R L) (big : cut < S.card)
    (flat : RelFlat ρ D F) (deficient : Fintype.card I < S.card + (R - ρ F)) :
    ∃ b, 0 < b ∧ b ≤ R ∧ LargeTest ρ D R cut L S F b := by
  have ne := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) big)
  obtain ⟨i,hi,least⟩ := exists_min_image S (fun i => (L i \ F).card) ne
  have q : LargeTest ρ D R cut L S F (L i \ F).card :=
    ⟨big,flat,deficient,least,i,hi,rfl⟩
  exact ⟨_,(h.between q).1,(h.between q).2.1,q⟩

def tests (ρ : Finset E → ℕ) (D : Finset E) (R cut : ℕ)
    (L : I → Finset E) (b : ℕ) : Finset (Finset I × Finset E) := by
  classical
  exact univ.filter fun p => LargeTest ρ D R cut L p.1 p.2 b

omit [DecidableEq I] in
theorem mem_tests {p : Finset I × Finset E} :
    p ∈ tests ρ D R cut L b ↔ LargeTest ρ D R cut L p.1 p.2 b := by
  classical
  simp [tests]

def codes (D : Finset E) (b : ℕ) : Finset (I × Finset I × Finset E × Finset E) :=
  univ ×ˢ smallSets univ b ×ˢ smallSets D b ×ˢ smallSets D b

def decode (ρ : Finset E → ℕ) (D : Finset E) (L : I → Finset E)
    (p : I × Finset I × Finset E × Finset E) : Finset I × Finset E :=
  (univ \ p.2.1, D ∩ closure ρ ((L p.1 \ p.2.2.1) ∪ p.2.2.2))

theorem LiveFamily.encoded (h : LiveFamily ρ D R L) :
    tests ρ D R cut L b ⊆ (codes D b).image (decode ρ D L) := by
  rintro ⟨S,F⟩ hp
  have q : LargeTest ρ D R cut L S F b := mem_tests.mp hp
  obtain ⟨i,hi,eq⟩ := q.attains
  have rn : (univ \ S).card ≤ b := by
    have := (h.between q).2.2
    have := q.deficient
    have c := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at c
    omega
  obtain ⟨U,sub,size,rk⟩ := extend_rank h.law F (L i ∩ F) inter_subset_right
  have ub : U.card ≤ b := by
    have row : ρ (L i) = (L i).card := (h.rank i).trans (h.size i).symm
    rw [indep_subset h.law row inter_subset_left] at size
    have := card_sdiff_add_card_inter (L i) F
    have := h.size i
    have := card_le_univ S
    have := q.deficient
    omega
  refine mem_image.mpr ⟨(i,univ \ S,L i \ F,U),?_,?_⟩
  · exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_smallSets.mpr ⟨subset_univ _,rn⟩,mem_product.mpr
      ⟨mem_smallSets.mpr ⟨sdiff_subset.trans (h.sub i),eq.le⟩,
       mem_smallSets.mpr ⟨sub.trans q.flat.1,ub⟩⟩⟩⟩
  · have first : (univ \ (univ \ S)) = S := by ext a; simp
    have second : (L i \ (L i \ F)) = L i ∩ F := by
      ext a
      simp only [mem_sdiff,mem_inter]
      tauto
    unfold decode
    dsimp only
    rw [first,second,recover_flat h.law q.flat (union_subset inter_subset_right sub) rk]

/-- A polynomial-to-the-b bound that needs no enumeration of the
independent spanning sets of a near-full flat. -/
theorem LiveFamily.count (h : LiveFamily ρ D R L) (cut b : ℕ) :
    (tests ρ D R cut L b).card ≤ Fintype.card I *
      ((Fintype.card I + 1) ^ b * ((D.card + 1) ^ b * (D.card + 1) ^ b)) := by
  refine (card_le_card h.encoded).trans (card_image_le.trans ?_)
  unfold codes
  rw [card_product,card_product,card_product,card_univ]
  have bd := smallSets_card (univ : Finset I) b
  rw [card_univ] at bd
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul bd
    (Nat.mul_le_mul (smallSets_card _ _) (smallSets_card _ _)))

end RotaPacking
