module

public import RotaRectangular.Packing.Loss
public import RotaRectangular.Packing.Flats

/-! Small groups are protected against adversarial deletions. Large
groups are protected by individually monitored sets of witnesses outside
low-rank flats. These two facts imply the rank-deficit inequality. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I J C : Type*} [DecidableEq E] {ρ : Finset E → ℕ} {A : I → Finset E}
  {g : C → Guard J E} {k cut : ℕ} {j : J} {X : Finset E}

def Stable (ρ : Finset E → ℕ) (A : I → Finset E) (k cut : ℕ) : Prop :=
  ∀ (S : Finset I), S.card ≤ cut → ∀ U ⊆ S.biUnion A,
    (S.biUnion A \ U).card ≤ 2 * k * S.card → S.card ≤ ρ U

def Lists (A : I → Finset E) (g : C → Guard J E) (j : J) (k : ℕ) : Prop :=
  ∀ i, ∃ c, (g c).owner = j ∧ (g c).watch = A i ∧ (g c).limit ≤ k

def Witnessed (ρ : Finset E → ℕ) (A : I → Finset E) (g : C → Guard J E)
    (j : J) (k cut : ℕ) : Prop :=
  ∀ (S : Finset I), cut < S.card → ∀ F, ρ F < S.card →
    ∃ c, (g c).owner = j ∧ (g c).watch ⊆ S.biUnion A \ F ∧
      (g c).limit + ((k * (S.card - ρ F) : ℕ) : ℝ) ≤ (g c).watch.card

theorem union_available (A : I → Finset E) (X : Finset E) (S : Finset I) :
    S.biUnion (available A X) = S.biUnion A \ X := by
  ext e
  simp only [mem_biUnion,mem_sdiff,available]
  exact ⟨fun ⟨i,hi,h,hx⟩ => ⟨⟨i,hi,h⟩,hx⟩,fun ⟨⟨i,hi,h⟩,hx⟩ => ⟨i,hi,h,hx⟩⟩

theorem list_loss (lists : Lists A g j k)
    (safe : ∀ c, (g c).owner = j → hits (g c).watch X < (g c).limit)
    (S : Finset I) : (S.biUnion A ∩ X).card ≤ k * S.card := by
  rw [biUnion_inter]
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ S, k := by
      apply sum_le_sum
      intro i _
      obtain ⟨c,hc,eq,limit⟩ := lists i
      have le := (safe c hc).le.trans limit
      rw [eq] at le
      exact Nat.cast_le.mp le
    _ = _ := by simp [Nat.mul_comm]

theorem Stable.outside (law : RankLaw ρ) (small : Stable ρ A k cut)
    {S : Finset I} (hs : S.card ≤ cut) {F : Finset E} (lt : ρ F < S.card)
    (loss : (S.biUnion A ∩ X).card ≤ k * S.card) :
    k * (S.card - ρ F) ≤ (S.biUnion (available A X) \ F).card := by
  rw [union_available]
  by_contra! bad
  let U := S.biUnion A ∩ F
  have sub : S.biUnion A \ U ⊆ (S.biUnion A ∩ X) ∪ ((S.biUnion A \ X) \ F) := by
    intro e he
    obtain ⟨hb,hu⟩ := mem_sdiff.mp he
    by_cases hx : e ∈ X
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hb,hx⟩))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb,hx⟩,
        fun hf => hu (mem_inter.mpr ⟨hb,hf⟩)⟩))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have diff := Nat.mul_le_mul_left k (Nat.sub_le S.card (ρ F))
  have cost : (S.biUnion A \ U).card ≤ 2 * k * S.card := by
    rw [mul_assoc]
    omega
  have rank := small S hs U inter_subset_left cost
  exact lt.not_ge (rank.trans (law.mono inter_subset_right))

theorem Witnessed.outside (large : Witnessed ρ A g j k cut)
    (safe : ∀ c, (g c).owner = j → hits (g c).watch X < (g c).limit)
    {S : Finset I} (hs : cut < S.card) {F : Finset E} (lt : ρ F < S.card) :
    k * (S.card - ρ F) ≤ (S.biUnion (available A X) \ F).card := by
  rw [union_available]
  obtain ⟨c,hc,sub,size⟩ := large S hs F lt
  have incl : (g c).watch \ X ⊆ (S.biUnion A \ X) \ F := by
    intro e he
    obtain ⟨he,hx⟩ := mem_sdiff.mp he
    obtain ⟨hb,hf⟩ := mem_sdiff.mp (sub he)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb,hx⟩,hf⟩
  refine le_trans ?_ (card_le_card incl)
  have eq : (((g c).watch \ X).card : ℝ) + hits (g c).watch X = (g c).watch.card := by
    unfold hits
    exact_mod_cast card_sdiff_add_card_inter (g c).watch X
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith [safe c hc])

/-- Section 10.4. Tests with sufficient rank hold automatically. -/
theorem enough_after_deletion (law : RankLaw ρ) (lists : Lists A g j k)
    (small : Stable ρ A k cut) (large : Witnessed ρ A g j k cut)
    (safe : ∀ c, (g c).owner = j → hits (g c).watch X < (g c).limit) :
    Enough ρ (available A X) k := by
  intro S F
  by_cases lt : ρ F < S.card
  · have need : k * (S.card - ρ F) ≤ (S.biUnion (available A X) \ F).card := by
      rcases le_or_gt S.card cut with hs|hs
      · exact Stable.outside law small hs lt (list_loss lists safe S)
      · exact large.outside safe hs lt
    rw [Nat.mul_sub] at need
    omega
  · exact (Nat.mul_le_mul_left _ (le_of_not_gt lt)).trans (Nat.le_add_right _ _)

end RotaPacking
