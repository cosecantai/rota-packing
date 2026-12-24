module

public import RotaRectangular.Packing.LargeMarks

/-! Small groups of early rows. A failed rank test has a short marked
spanning set. We sum over the possible witnesses by exponential tilting,
retaining the probability of marking the whole spanning set. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I Ω : Type*} [DecidableEq E] [Fintype E] [Fintype I] [DecidableEq I]
  [Fintype Ω] {ρ : Finset E → ℕ} {L : I → Finset E} {D : Finset E}
  {P : Law Ω} {X : Ω → Finset E} {q μ : ℝ} {R cut k : ℕ}

omit [Fintype E] [DecidableEq I] [Fintype I] in
theorem LiveFamily.union_size (h : LiveFamily ρ D R L) (S : Finset I) :
    (S.biUnion L).card = S.card * R := by
  rw [card_biUnion (h.sep.pairwise S)]
  simp [h.size]

omit [Fintype E] [DecidableEq I] [Fintype I] in
theorem LiveFamily.union_sub (h : LiveFamily ρ D R L) (S : Finset I) :
    S.biUnion L ⊆ D := by
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact h.sub i hi

omit [DecidableEq I] [Fintype I] in
theorem LiveFamily.many_outside (h : LiveFamily ρ D R L) (S : Finset I) (W : Finset E) :
    S.card * (R - W.card) ≤ (S.biUnion L \ closure ρ W).card := by
  rw [← h.sep.sum_outside]
  have eq : S.card * (R - W.card) = ∑ _i ∈ S, (R - W.card) := by simp
  rw [eq]
  apply sum_le_sum
  intro i _
  have ind := (h.rank i).trans (h.size i).symm
  have le : ρ (L i ∩ closure ρ W) ≤ ρ (closure ρ W) := h.law.mono inter_subset_right
  rw [indep_subset h.law ind inter_subset_left,rank_closure h.law] at le
  have := h.law.bound W
  have := card_sdiff_add_card_inter (L i) (closure ρ W)
  have := h.size i
  omega

omit [DecidableEq I] [Fintype I] in
theorem LiveFamily.many_mean (h : LiveFamily ρ D R L) (S : Finset I) (W : Finset E)
    (few : 4 * W.card < 3 * R) (nn : 0 ≤ q) (scale : 4 * μ ≤ 5 * R * q) :
    μ * S.card / 5 ≤ ((S.biUnion L \ closure ρ W).card : ℝ) * q := by
  have three := h.many_outside S W
  have le : S.card * R ≤ 4 * (S.biUnion L \ closure ρ W).card := by
    have aux : R ≤ 4 * (R - W.card) := by omega
    have := Nat.mul_le_mul_left S.card aux
    rw [mul_left_comm] at this
    omega
  have le' : (S.card : ℝ) * R ≤ 4 * (S.biUnion L \ closure ρ W).card := by exact_mod_cast le
  linarith [mul_le_mul_of_nonneg_right le' nn,
    mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg S.card)]

/-- Rank after all deletions of size at most 2 k s, before proposals. -/
def sturdy (ρ : Finset E → ℕ) (A : I → Finset E) (R k : ℕ) (μ : ℝ) (S : Finset I) :=
  ∀ U ⊆ S.biUnion A, (S.biUnion A \ U).card ≤ 2 * k * S.card →
    3 * R ≤ 4 * ρ U ∨ μ * S.card ≤ 10000 * ρ U

def shortSets (T : Finset E) (R : ℕ) (a : ℝ) :=
  T.powerset.filter fun W => 4 * W.card < 3 * R ∧ 10000 * (W.card : ℝ) < a

omit [DecidableEq I] [Fintype I] in
theorem short_witness (law : RankLaw ρ) (S : Finset I) (Z : Finset E)
    (bad : ¬ sturdy ρ (thin L Z) R k μ S) :
    ∃ W ∈ shortSets (S.biUnion L) R (μ * S.card),
      W ⊆ Z ∧ hits (S.biUnion L \ closure ρ W) Z ≤ 2 * (k : ℝ) * S.card := by
  unfold sturdy at bad
  push Not at bad
  obtain ⟨U,subU,del,low,small⟩ := bad
  obtain ⟨W,subW,size,rk⟩ := spanning_subset law U
  rw [thin_union] at subU del
  have inside := subW.trans subU
  have close : U ⊆ closure ρ W := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,le_antisymm
      ((law.mono (insert_subset he subW)).trans_eq rk.symm) (law.mono (subset_insert _ _))⟩
  refine ⟨W,mem_filter.mpr ⟨mem_powerset.mpr (inside.trans inter_subset_left),
    by rw [size]; exact ⟨low,small⟩⟩,inside.trans inter_subset_right,?_⟩
  have sub : (S.biUnion L \ closure ρ W) ∩ Z ⊆ (S.biUnion L ∩ Z) \ U := by
    intro e he
    obtain ⟨ho,hz⟩ := mem_inter.mp he
    obtain ⟨he,hn⟩ := mem_sdiff.mp ho
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨he,hz⟩,fun hu => hn (close hu)⟩
  unfold hits
  exact_mod_cast (card_le_card sub).trans del

theorem exp_neg_ten_le : Real.exp (-10) ≤ 1 / 1024 := by
  have ht := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le 10
  rw [← Real.exp_nat_mul] at ht
  norm_num at ht ⊢
  exact ht

omit [DecidableEq I] [Fintype I] [Fintype E] in
theorem LiveFamily.short_cost (h : LiveFamily ρ D R L) (S : Finset I)
    (hq : 0 ≤ q) (hμ : 0 ≤ μ) (up : R * q ≤ 2 * μ) :
    ∑ W ∈ shortSets (S.biUnion L) R (μ * S.card), q ^ W.card ≤
      Real.exp (μ * S.card / 100) := by
  let V := shortSets (S.biUnion L) R (μ * S.card)
  have sub : V ⊆ (S.biUnion L).powerset := filter_subset _ _
  have size (W : Finset E) (hw : W ∈ V) : (W.card : ℝ) ≤ μ * S.card / 10000 := by
    linarith [(mem_filter.mp hw).2.2]
  refine (small_sum _ sub size hq (show 0 ≤ (10 : ℝ) by norm_num)).trans ?_
  rw [h.union_size,Nat.cast_mul,Real.exp_le_exp]
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) hq
  have bound := mul_le_mul_of_nonneg_left exp_neg_ten_le
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) R) nn)
  linarith [mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) S.card),
    mul_nonneg hμ (Nat.cast_nonneg (α := ℝ) S.card)]

omit [DecidableEq I] [Fintype I] in
theorem LiveFamily.sturdy_tail (h : LiveFamily ρ D R L) (S : Finset I)
    (marks : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1) (hμ : 0 ≤ μ)
    (lo : 4 * μ ≤ 5 * R * q) (up : R * q ≤ 2 * μ) (tiny : 1000 * (k : ℝ) ≤ μ) :
    P.pr (fun ω => ¬ sturdy ρ (thin L (X ω)) R k μ S) ≤
      Real.exp (-(μ * S.card) / 20) := by
  let V := shortSets (S.biUnion L) R (μ * S.card)
  let bad (W : Finset E) (ω : Ω) := W ⊆ X ω ∧
    hits (S.biUnion L \ closure ρ W) (X ω) ≤ 2 * (k : ℝ) * S.card
  have per (W : Finset E) (hw : W ∈ V) : P.pr (bad W) ≤
      q ^ W.card * Real.exp (-(3 * μ * S.card) / 50) := by
    obtain ⟨sub,lt,_⟩ := mem_filter.mp hw
    have wd := (mem_powerset.mp sub).trans (h.union_sub S)
    have dis : Disjoint W (S.biUnion L \ closure ρ W) :=
      disjoint_left.mpr (fun _ he h' => (mem_sdiff.mp h').2 (subset_closure _ _ he))
    refine (marks.lower hq wd (sdiff_subset.trans (h.union_sub S)) dis
      (2 * (k : ℝ) * S.card) (A := bad W) (fun _ hb => hb)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.1 _)
    rw [Real.exp_le_exp]
    linarith [h.many_mean S W lt hq.1 lo,
      mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) S.card),
      mul_nonneg hμ (Nat.cast_nonneg (α := ℝ) S.card)]
  refine (P.union_bound V bad (fun ω => short_witness h.law S (X ω))).trans ?_
  refine (sum_le_sum per).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (h.short_cost S hq.1 hμ up) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

omit [DecidableEq I] [Fintype I] [Fintype E] in
theorem LiveFamily.list_tail (h : LiveFamily ρ D R L) (i : I)
    (marks : Marks P X (fun _ => q) D) (hq : 0 ≤ q ∧ q ≤ 1)
    (up : 6 * R * q ≤ 7 * μ) :
    P.pr (fun ω => 2 * μ < ((thin L (X ω) i).card : ℝ)) ≤ Real.exp (-μ / 8) := by
  refine le_trans (marks.upper_tail hq (h.sub i) (2 * μ) (fun _ hh => hh.le)) ?_
  rw [h.size,Real.exp_le_exp]
  linarith

omit [DecidableEq I] in
/-- Sum a family of exponential failure bounds over every nonempty
subset. This removes the need for a separate estimate at each size. -/
theorem subset_tail {bad : Finset I → Ω → Prop} {a : ℝ}
    (h : ∀ S, P.pr (bad S) ≤ Real.exp (-(a * S.card))) :
    P.pr (fun ω => ∃ S, S.Nonempty ∧ bad S ω) ≤
      (1 + Real.exp (-a)) ^ Fintype.card I - 1 := by
  classical
  let V := (univ : Finset (Finset I)).erase ∅
  have cover (ω : Ω) (hh : ∃ S, S.Nonempty ∧ bad S ω) : ∃ S ∈ V, bad S ω := by
    obtain ⟨S,ne,hs⟩ := hh
    exact ⟨S,mem_erase.mpr ⟨ne.ne_empty,mem_univ _⟩,hs⟩
  refine (P.union_bound V bad cover).trans ((sum_le_sum (fun S _ => h S)).trans ?_)
  have eq (S : Finset I) : Real.exp (-(a * S.card)) = Real.exp (-a) ^ S.card := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [eq]
  have total := tilted_sum (univ : Finset I) (Real.exp (-a))
  rw [powerset_univ,card_univ] at total
  have e := sum_erase_add (univ : Finset (Finset I))
    (fun S => Real.exp (-a) ^ S.card) (mem_univ ∅)
  rw [total,card_empty,pow_zero] at e
  unfold V
  linarith

end RotaPacking
