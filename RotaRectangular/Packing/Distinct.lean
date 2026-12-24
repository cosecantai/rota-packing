module

public import RotaRectangular.Packing.Walk
public import RotaRectangular.Packing.Kernel

/-! Counting ordered witnesses with distinct labels. This is useful both
for ordinary factorial moments and for losses with distinct causes. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Tuples

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  {L : Finset I} {F : Finset K} {c : I → K} {s t : ℕ} {a b : ℝ}

def fits (L : Finset I) (c : I → K) (F : Finset K) (f : Fin t → I) :=
  Function.Injective (c ∘ f) ∧ ∀ i, f i ∈ L ∧ c (f i) ∉ F

def limited (L : Finset I) (c : I → K) (b : ℝ) :=
  ∀ y, ((L.filter fun i => c i = y).card : ℝ) ≤ b

omit [Fintype I] [DecidableEq I] in
theorem extend {x : I} {f : Fin t → I} (hx : x ∈ L) (out : c x ∉ F)
    (ok : fits L c (insert (c x) F) f) : fits L c F (Fin.cons x f) := by
  have eq : c ∘ Fin.cons x f = Fin.cons (c x) (c ∘ f) := by
    funext i
    cases i using Fin.cases <;> simp
  refine ⟨?_,?_⟩
  · rw [eq]
    apply Fin.cons_injective_of_injective _ ok.1
    rintro ⟨i,he⟩
    exact (ok.2 i).2 (mem_insert.mpr (Or.inl he))
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hx,out⟩
    | succ i =>
      rw [Fin.cons_succ]
      exact ⟨(ok.2 i).1,fun h => (ok.2 i).2 (mem_insert_of_mem h)⟩

omit [Fintype I] in
theorem remaining (cap : limited L c b) (F : Finset K) :
    (L.card : ℝ) - F.card * b ≤ (L.filter fun i => c i ∉ F).card := by
  let D (y : K) := L.filter fun i => c i = y
  let A := L.filter fun i => c i ∉ F
  have sub : L ⊆ A ∪ F.biUnion D := by
    intro x hx
    by_cases h : c x ∈ F
    · exact mem_union_right _ (mem_biUnion.mpr ⟨c x,h,mem_filter.mpr ⟨hx,rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  have le := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le (s:=F) (t:=D)) _))
  have real := Nat.cast_le (α:=ℝ) |>.mpr le
  rw [Nat.cast_add,Nat.cast_sum] at real
  have upper : (∑ y ∈ F, ((D y).card:ℝ)) ≤ F.card * b := by
    simpa using sum_le_sum (s:=F) (fun y _ => cap y)
  exact sub_le_iff_le_add.mpr (real.trans (add_le_add le_rfl upper))

theorem lower (cap : limited L c b) (nb : 0 ≤ b) (na : 0 ≤ a)
    (size : a + (t:ℝ) * b ≤ L.card) :
    a^t ≤ ∑ f : Fin t → I, bit (fits L c ∅ f) := by
  suffices aux : ∀ s : ℕ, ∀ F : Finset K, F.card + s ≤ t →
      a^s ≤ ∑ f : Fin s → I, bit (fits L c F f) from aux t ∅ (by simp)
  intro s
  induction s with
  | zero =>
    intro F _
    have h (f : Fin 0 → I) : fits L c F f :=
      ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    simp [bit_yes (h _)]
  | succ s ih =>
    intro F used
    let A := L.filter fun x => c x ∉ F
    have bd := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (by omega : F.card ≤ t)) nb
    have lo : a ≤ (A.card:ℝ) := (show a ≤ (L.card:ℝ) - F.card * b by linarith).trans
      (remaining cap F)
    rw [Walk.sum_cons,pow_succ']
    calc
      _ ≤ (A.card:ℝ) * (a^s) := by gcongr
      _ = ∑ _x ∈ A, a^s := by simp
      _ ≤ ∑ x ∈ A, ∑ f : Fin s → I, bit (fits L c F (Fin.cons x f)) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hl,hn⟩ := mem_filter.mp hx
        have sz : (insert (c x) F).card + s ≤ t := by rw [card_insert_of_notMem hn]; omega
        exact (ih _ sz).trans (sum_le_sum fun _ _ => bit_mono (extend hl hn))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun _ _ _ => sum_nonneg fun _ _ => bit_nn _)

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem fits_injective {f : Fin t → I} (h : fits L c F f) : Function.Injective f :=
  fun _ _ e => h.1 (congrArg c e)

omit [DecidableEq I] in
theorem identity (L : Finset K) : limited L id 1 := by
  intro y
  have le : (L.filter fun i => id i = y) ⊆ {y} :=
    fun _ hi => mem_singleton.mpr (mem_filter.mp hi).2
  exact_mod_cast ((card_le_card le).trans_eq (card_singleton y))

end RotaPacking.Tuples
