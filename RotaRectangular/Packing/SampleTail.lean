module

public import RotaRectangular.Packing.Unpadded

/-! Bounds for a single sampled neighbourhood. A weighted product handles
forced edges and a restricted right set simultaneously. An adaptive product
charges exact first-hit rates when a right set must be avoided. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Walk

namespace RotaPacking

variable {Y : Type*} [DecidableEq Y]

theorem bit_sum (T Z : Finset Y) :
    (∑ y ∈ T, bit (y ∈ Z)) = ((T ∩ Z).card : ℝ) := by
  have eq : ∑ y ∈ T, bit (y ∈ Z) = ∑ y ∈ T, if y ∈ Z then (1 : ℝ) else 0 :=
    sum_congr rfl (fun y _ => by by_cases hy : y ∈ Z <;> simp [hy])
  rw [eq,sum_boole,filter_mem_eq_inter]

namespace Padded

variable [Fintype Y] {w k m : ℝ} {h : ℕ} {T : Finset Y}

def offer (k : ℝ) (R Z : Finset Y) (y : Y) := if y ∈ R then k else bit (y ∈ Z)

omit [Fintype Y] in
theorem offer_eq (k : ℝ) {R Z S : Finset Y} (mem : R ⊆ S) (sub : S ⊆ Z) :
    (∏ y ∈ S, offer k R Z y) = k ^ R.card := by
  calc
    _ = ∏ y ∈ S, if y ∈ R then k else 1 := by
      exact prod_congr rfl (fun y hy => by simp [offer,sub hy])
    _ = _ := by rw [prod_ite_mem,inter_eq_right.mpr mem,prod_const]

omit [Fintype Y] in
theorem offer_bound (kn : 0 ≤ k) (R Z : Finset Y) {U : Finset Y} (sub : U ⊆ T) :
    ∑ y ∈ U, offer k R Z y ≤ (T ∩ Z).card + k * (R.card : ℝ) := by
  calc
    _ ≤ ∑ y ∈ U, (bit (y ∈ Z) + k * bit (y ∈ R)) := by
      refine sum_le_sum (fun y _ => ?_)
      by_cases hy : y ∈ R
      · simpa [offer,hy] using (show k ≤ bit (y ∈ Z) + k from le_add_of_nonneg_left (bit_nn _))
      · simp [offer,hy]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,bit_sum,bit_sum]
      exact add_le_add (Nat.cast_le.mpr (card_le_card (inter_subset_inter_right sub)))
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_right)) kn)

theorem forced (hw : 0 < w) (room : w + h ≤ T.card) (base : 0 < m) (floor : m + h ≤ T.card)
    (kn : 0 ≤ k) (R Z : Finset Y) :
    k ^ R.card * (sample hw T : Law (Path h (Option Y))).pr
        (fun a => R ⊆ seen h a ∧ seen h a ⊆ Z) ≤
      Real.exp (h * (((T ∩ Z).card + k * (R.card : ℝ))/m - 1)) := by
  let Q : Law (Path h (Option Y)) := sample hw T
  let c := ((T ∩ Z).card + k * (R.card : ℝ))/m
  have nn (y : Y) : 0 ≤ offer k R Z y := by unfold offer; split; exact kn; exact bit_nn _
  have bound (U : Finset Y) (sub : U ⊆ T) (size : T.card ≤ U.card + h) :
      ∑ y ∈ U, offer k R Z y ≤ c * U.card := by
    have s := Nat.cast_le (α := ℝ) |>.mpr size
    rw [Nat.cast_add] at s
    have le : m ≤ (U.card : ℝ) := by linarith
    refine (offer_bound kn R Z sub).trans ?_
    calc
      _ = c * m := (div_mul_cancel₀ _ base.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left le (by unfold c; positivity)
  have cp : 0 ≤ c := by unfold c; positivity
  have moment := sampling_moment hw room (offer k R Z) nn cp bound
  have exp : c^h ≤ Real.exp (h * (c-1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ cp (by linarith [Real.add_one_le_exp (c-1)]) _
  refine le_trans ?_ (moment.trans exp)
  rw [Law.pr,← Law.mean_scale]
  apply Law.mean_mono
  intro a
  by_cases ha : R ⊆ seen h a ∧ seen h a ⊆ Z
  · rw [bit_yes ha,mul_one,offer_eq k ha.1 ha.2]
  · rw [bit_no ha,mul_zero]; exact prod_nonneg fun _ _ => nn _

def alive (Z : Finset Y) (t : ℕ) (a : Path h (Option Y)) (x : Option Y) :=
  bit (Disjoint (seen t a) Z ∧ ∀ y ∈ Z, x ≠ some y)

theorem no_hit (hw : 0 < w) (room : w + h ≤ T.card) (Z : Finset Y) :
    (sample hw T : Law (Path h (Option Y))).pr (fun a => Disjoint (seen h a) Z) ≤
      Real.exp (-(h * ((T ∩ Z).card : ℝ) / T.card)) := by
  let C := ((T ∩ Z).card : ℝ) / T.card
  have tp : 0 < (T.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have cn : 0 ≤ 1 - C :=
    sub_nonneg.mpr ((div_le_one tp).mpr (Nat.cast_le.mpr (card_le_card inter_subset_left)))
  have bound (t : ℕ) (ht : t < h) (a : Path h (Option Y)) (ha : (sample hw T).w a ≠ 0) :
      (transition hw T t (take t a)).mean (alive Z t (take t a)) ≤ 1 - C := by
    rw [step_mean ha room ht]
    let U := T \ seen t a
    have pos : 0 < (U.card : ℝ) := hw.trans_le (remaining room a ht.le)
    by_cases dis : Disjoint (seen t a) Z
    · have sub : T ∩ Z ⊆ U := by
        intro y hy
        exact mem_sdiff.mpr ⟨(mem_inter.mp hy).1,disjoint_right.mp dis (mem_inter.mp hy).2⟩
      have eq : ∑ y ∈ U, alive Z t (take t a) (some y) = U.card - ((T ∩ Z).card : ℝ) := by
        calc
          _ = ∑ y ∈ U, (1 - bit (y ∈ T ∩ Z)) := by
            refine sum_congr rfl fun y hy => ?_
            have hT := (mem_sdiff.mp hy).1
            by_cases hZ : y ∈ Z <;> simp [alive,seen_past,dis,hT,hZ,eq_comm (a := y)]
          _ = _ := by rw [sum_sub_distrib,bit_sum,inter_eq_right.mpr sub]; simp
      rw [eq,sub_div,div_self pos.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) pos
        (Nat.cast_le.mpr (card_le_card sdiff_subset))) _
    · simp [alive,seen_past,dis,cn]
  have moment := payoff_bound (transition (h := h) hw T) (alive Z) (fun _ => 1-C)
    (fun _ _ _ => bit_nn _) (fun _ _ => cn) bound le_rfl
  have exp : (∏ _i ∈ range h, (1-C)) ≤ Real.exp (-(h * ((T ∩ Z).card : ℝ) / T.card)) := by
    rw [prod_const,card_range,show -(h * ((T ∩ Z).card : ℝ) / T.card) = h * (-C) by
      unfold C; ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ cn (by linarith [Real.add_one_le_exp (-C)]) _
  refine le_trans ?_ (moment.trans exp)
  apply Law.mean_mono
  intro a
  by_cases dis : Disjoint (seen h a) Z
  · rw [bit_yes dis]
    refine le_of_eq (prod_eq_one (fun t ht => ?_)).symm
    have th := mem_range.mp ht
    have sub : seen t a ⊆ seen h a := by
      intro y hy
      obtain ⟨i,hi,e⟩ := mem_seen.mp hy
      exact mem_seen.mpr ⟨i,hi.trans th,e⟩
    exact bit_yes ⟨by rw [seen_past]; exact dis.mono_left sub,
      fun y hy e => disjoint_right.mp dis hy (mem_seen.mpr ⟨t,th,e⟩)⟩
  · rw [bit_no dis]
    exact prod_nonneg (fun _ _ => bit_nn _)

end Padded
end RotaPacking
