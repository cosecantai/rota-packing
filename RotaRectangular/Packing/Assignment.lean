module

public import RotaRectangular.Packing.Active
public import RotaRectangular.Packing.EarlyMarginal
public import RotaRectangular.Packing.Partners

/-! Project a full matching to the active columns. Reindexing preserves
the prescribed-tuple event. On support each selected entry is live. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Walk

namespace RotaPacking.Main

abbrev Matching (X : Type*) {Y : Type*} (U : Finset Y) (d : ℕ) := (X ⊕ Fin d) ≃ ↥U

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y]
  {L : X → Finset Y} {U : Finset Y} {B J η : ℝ} {d h l : ℕ}
  {ι : I → X} {f : I → Y}

def chosen (M : Matching X U d) (x : X) : Y := (M (.inl x)).val

def matched (s : Stochastic (full L U d)) : Law (X → Y) :=
  (matching s).map chosen

def dummy (X : Type*) (d : ℕ) : Finset (X ⊕ Fin d) :=
  univ.map Function.Embedding.inr

def unused (U : Finset Y) (g : X → Y) := U \ univ.image g

def assigns (ι : I → X) (f : I → Y) (g : X → Y) := ∀ i, g (ι i) = f i

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem chosen_injective (M : Matching X U d) : Function.Injective (chosen M) :=
  fun _ _ eq => Sum.inl.inj (M.injective (Subtype.ext eq))

omit [Fintype Y] [DecidableEq X] in
theorem unused_iff (M : Matching X U d) (y : ↥U) :
    y.val ∈ unused U (chosen M) ↔ y ∈ Walk.partners (dummy X d) M := by
  rw [mem_partners]
  simp only [unused,mem_sdiff,y.property,true_and,mem_image,mem_univ,dummy,mem_map,
    Function.Embedding.inr_apply]
  have eq (x : X) : chosen M x = y.val ↔ Sum.inl x = M.symm y :=
    ⟨fun he => (Equiv.eq_symm_apply M).mpr (Subtype.ext he),
      fun he => congrArg Subtype.val ((Equiv.eq_symm_apply M).mp he)⟩
  simp only [eq]
  cases M.symm y <;> simp

omit [Fintype Y] in
theorem supported {s : Stochastic (full L U d)} {M : Matching X U d}
    (h : (matching s).w M ≠ 0) (x : X) : chosen M x ∈ L x := by
  have live : matchingWeight (full L U d) M ≠ 0 := by
    intro bad
    change matchingWeight (full L U d) M * 1 / _ ≠ 0 at h
    simp [bad] at h
  apply active_has (y:=M (.inl x))
  exact fun he => live (prod_eq_zero (mem_univ (Sum.inl x : X ⊕ Fin d)) he)

theorem support {s : Stochastic (full L U d)} {g : X → Y}
    (h : (matched s).w g ≠ 0) :
    Function.Injective g ∧ ∀ x, g x ∈ L x ∩ U := by
  rw [matched,Law.mass_map] at h
  by_contra bad
  apply h
  refine Eq.trans ?_ ((matching s).mean_const 0)
  apply Law.mean_congr
  intro M hm
  apply bit_no
  intro eq
  subst g
  exact bad ⟨chosen_injective M,fun x => mem_inter.mpr ⟨supported hm x,(M (.inl x)).property⟩⟩

omit [Fintype Y] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq Y] in
theorem assigns_iff (inside : ∀ i, f i ∈ U) (ι : I → X) (M : Matching X U d) :
    assigns ι f (chosen M) ↔
      prescribed (fun i => Sum.inl (ι i)) (fun i => (⟨f i,inside i⟩ : ↥U)) M :=
  ⟨fun h i => Subtype.ext (h i),fun h i => congrArg Subtype.val (h i)⟩

theorem matched_error (r : Regular (full L U d) B J) (a : Band B J η l h)
    (small : 4*η+3*B ≤ 1) (size : Fintype.card I ≤ l+1)
    (cheap : Fintype.card I * (4*η+3*B) ≤ 1)
    (inj : Function.Injective ι) (distinct : Function.Injective f)
    (live : ∀ i, f i ∈ L (ι i)) (inside : ∀ i, f i ∈ U) :
    |(matched r.toStochastic).pr (assigns ι f) - allowedMass (L ∘ ι) U| ≤
      (2 * Fintype.card I * (4*η+3*B)) * allowedMass (L ∘ ι) U := by
  let e (i : I) : X ⊕ Fin d := .inl (ι i)
  let g (i : I) : ↥U := ⟨f i,inside i⟩
  have row : Function.Injective e := fun _ _ he => inj (Sum.inl.inj he)
  have col : Function.Injective g := fun _ _ he => distinct (congrArg Subtype.val he)
  have step := prescribe_error r a small size cheap row col
  have eq : (∏ i, full L U d (e i) (g i)) = allowedMass (L ∘ ι) U :=
    prod_congr rfl (fun i _ => active_eq (y:=g i) (x:=ι i) (live i))
  rw [eq] at step
  have test : (fun M : Matching X U d => assigns ι f (chosen M)) = prescribed e g :=
    funext (fun M => propext (assigns_iff inside ι M))
  rw [matched,Law.pr_map,test]
  exact step

theorem matched_upper (r : Regular (full L U d) B J) (a : Band B J η l h)
    (small : 4*η+3*B ≤ 1) (size : Fintype.card I ≤ l+1)
    (inj : Function.Injective ι) (f : I → Y) :
    (matched r.toStochastic).pr (assigns ι f) ≤ (2*B)^(Fintype.card I) := by
  rw [matched,Law.pr_map]
  by_cases inside : ∀ i, f i ∈ U
  · let e (i : I) : X ⊕ Fin d := .inl (ι i)
    let g (i : I) : ↥U := ⟨f i,inside i⟩
    have row : Function.Injective e := fun _ _ he => inj (Sum.inl.inj he)
    have test : (fun M : Matching X U d => assigns ι f (chosen M)) = prescribed e g :=
      funext (fun M => propext (assigns_iff inside ι M))
    rw [test]
    exact prescribe_upper r a small size row g
  · have no (M : Matching X U d) : ¬ assigns ι f (chosen M) := by
      intro h
      exact inside (fun i => (h i) ▸ (M (.inl (ι i))).property)
    simp only [Law.pr,bit_no (no _),Law.mean_const]
    exact pow_nonneg (mul_nonneg (by norm_num) r.bound) _

end RotaPacking.Main
