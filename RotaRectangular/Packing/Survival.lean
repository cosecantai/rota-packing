module

public import RotaRectangular.Packing.Contractions
public import RotaRectangular.Packing.SmallMarks

/-! The small-group margin survives the temporary contractions.
The initial lists and marks are fixed for this conditional calculation.
The argument includes all permitted deletions and all groups. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I Ω κ : Type*} [DecidableEq E] [Fintype E] [Fintype I]
  [Fintype Ω] [DecidableEq κ] {ρ : Finset E → ℕ} {A : I → Finset E}
  {P : Law Ω} {H : ℕ → Ω → κ} {β μ : ℝ} {T R k cut : ℕ}

theorem exp_neg_twenty_le : Real.exp (-20) ≤ 1 / 1048576 := by
  have ht := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_ten_le 2
  rw [← Real.exp_nat_mul] at ht
  norm_num at ht ⊢
  exact ht

omit [Fintype E] [Fintype I] in
theorem deletion_count (S : Finset I)
    (size : ∀ i, ((A i).card : ℝ) ≤ 2 * μ) (tiny : 1000000000 * (k : ℝ) ≤ μ) :
    ((smallSets (S.biUnion A) (2 * k * S.card)).card : ℝ) ≤
      Real.exp (μ * S.card / 100000) := by
  let V := smallSets (S.biUnion A) (2 * k * S.card)
  have sub : V ⊆ (S.biUnion A).powerset := filter_subset _ _
  have few (U : Finset E) (hu : U ∈ V) : (U.card : ℝ) ≤ 2 * k * S.card := by
    exact_mod_cast (mem_smallSets.mp hu).2
  have cost := small_sum _ sub few (q := 1) zero_le_one (t := 20) (by norm_num)
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,one_mul] at cost
  have bound : ((S.biUnion A).card : ℝ) ≤ 2 * μ * S.card := by
    have le : ((S.biUnion A).card : ℝ) ≤ ∑ i ∈ S, ((A i).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := S) (t := A))
    refine le.trans ((sum_le_sum (fun i _ => size i)).trans_eq ?_)
    simp [mul_comm]
  refine cost.trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) S.card),
    mul_le_mul_of_nonneg_left exp_neg_twenty_le (Nat.cast_nonneg (α := ℝ) (S.biUnion A).card)]

namespace ProposalRun

variable (r : ProposalRun ρ P H β T)

omit [Fintype I] in
theorem fixed_survives (law : RankLaw ρ) (nn : 0 ≤ β) (few : 8 * T * β ≤ 1)
    (short : 4 * T ≤ R) (big : 20000 ≤ μ)
    (S : Finset I) (hs : 2 * S.card ≤ R) (base : sturdy ρ A R k μ S)
    (U : Finset E) (sub : U ⊆ S.biUnion A)
    (del : (S.biUnion A \ U).card ≤ 2 * k * S.card) :
    P.pr (fun a => residual ρ (r.seen T a) U < S.card) ≤
      Real.exp (-(μ * S.card) / 40000) := by
  rcases base U sub del with full|high
  · have ok (a : Ω) : S.card ≤ residual ρ (r.seen T a) U := by
      have lt := (law.bound (r.seen T a)).trans (r.seen_size le_rfl a)
      have le : ρ U ≤ ρ (r.seen T a ∪ U) := law.mono subset_union_right
      have := residual_eq law (r.seen T a) U
      omega
    have eq : (fun a => bit (residual ρ (r.seen T a) U < S.card)) = fun _ => 0 :=
      funext (fun a => bit_no (ok a).not_gt)
    rw [Law.pr,eq,P.mean_const]
    exact (Real.exp_pos _).le
  · have bound (a : Ω) (hlt : residual ρ (r.seen T a) U < S.card) :
        (ρ U : ℝ) ≤ 2 * r.loss U T a := by
      have hlt' : (residual ρ (r.seen T a) U : ℝ) < S.card := by exact_mod_cast hlt
      unfold loss
      linarith [mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) S.card)]
    exact (P.pr_mono bound).trans ((r.half_tail law nn few U).trans
      (Real.exp_le_exp.mpr (by linarith)))

omit [Fintype I] in
theorem group_survives (law : RankLaw ρ) (nn : 0 ≤ β) (few : 8 * T * β ≤ 1)
    (short : 4 * T ≤ R) (big : 20000 ≤ μ) (tiny : 1000000000 * (k : ℝ) ≤ μ)
    (size : ∀ i, ((A i).card : ℝ) ≤ 2 * μ)
    (S : Finset I) (hs : 2 * S.card ≤ R) (base : sturdy ρ A R k μ S) :
    P.pr (fun a => ∃ U ⊆ S.biUnion A, (S.biUnion A \ U).card ≤ 2 * k * S.card ∧
      residual ρ (r.seen T a) U < S.card) ≤ Real.exp (-(μ * S.card) / 100000) := by
  let Z := S.biUnion A
  let V := smallSets Z (2 * k * S.card)
  let bad (W : Finset E) (a : Ω) := residual ρ (r.seen T a) (Z \ W) < S.card
  have bound (W : Finset E) (hw : W ∈ V) :
      P.pr (bad W) ≤ Real.exp (-(μ * S.card) / 40000) := by
    have less : Z \ (Z \ W) ⊆ W := by
      intro e he
      obtain ⟨hz,hn⟩ := mem_sdiff.mp he
      by_contra hn'
      exact hn (mem_sdiff.mpr ⟨hz,hn'⟩)
    exact r.fixed_survives law nn few short big S hs base _ sdiff_subset
      ((card_le_card less).trans (mem_smallSets.mp hw).2)
  refine le_trans (P.union_bound V bad ?_) ?_
  · rintro a ⟨U,sub,del,badU⟩
    refine ⟨Z \ U,mem_smallSets.mpr ⟨sdiff_subset,del⟩,?_⟩
    have eq : Z \ (Z \ U) = U := by
      ext e
      simp only [mem_sdiff]
      exact ⟨fun h => by_contra fun hn => h.2 ⟨h.1,hn⟩,fun he => ⟨sub he,fun hh => hh.2 he⟩⟩
    unfold bad
    rw [eq]
    exact badU
  · refine (sum_le_sum bound).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have pos : 0 ≤ μ := by linarith
    refine (mul_le_mul_of_nonneg_right (deletion_count S size tiny)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_nonneg pos (Nat.cast_nonneg (α := ℝ) S.card)]

/-- Uniformly over all early row groups and all allowed deletions. -/
theorem all_stable (law : RankLaw ρ) (nn : 0 ≤ β) (few : 8 * T * β ≤ 1)
    (short : 4 * T ≤ R) (hs : 2 * cut ≤ R)
    (big : 20000 ≤ μ) (tiny : 1000000000 * (k : ℝ) ≤ μ)
    (size : ∀ i, ((A i).card : ℝ) ≤ 2 * μ)
    (base : ∀ S, S.card ≤ cut → sturdy ρ A R k μ S) :
    P.pr (fun a => ¬ Stable (residual ρ (r.seen T a)) A k cut) ≤
      (1 + Real.exp (-(μ / 100000))) ^ Fintype.card I - 1 := by
  let bad (S : Finset I) (a : Ω) := S.card ≤ cut ∧
    ∃ U ⊆ S.biUnion A, (S.biUnion A \ U).card ≤ 2 * k * S.card ∧
      residual ρ (r.seen T a) U < S.card
  have cover (a : Ω) (fail : ¬ Stable (residual ρ (r.seen T a)) A k cut) :
      ∃ S, S.Nonempty ∧ bad S a := by
    unfold Stable at fail
    push Not at fail
    obtain ⟨S,le,U,sub,del,lt⟩ := fail
    exact ⟨S,card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) lt),le,U,sub,del,lt⟩
  refine (P.pr_mono cover).trans (subset_tail (fun S => ?_))
  by_cases le : S.card ≤ cut
  · refine le_trans ?_ ((r.group_survives law nn few short big tiny size S
      (by omega) (base _ le)).trans_eq (congrArg Real.exp (by ring)))
    exact P.pr_mono (fun _ h => h.2)
  · have eq : (fun a => bit (bad S a)) = fun _ => 0 :=
      funext fun a => bit_no (fun h : bad S a => le h.1)
    rw [Law.pr,eq,P.mean_const]
    exact (Real.exp_pos _).le

end ProposalRun
end RotaPacking
