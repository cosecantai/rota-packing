module

public import RotaRectangular.Peak
public import RotaRectangular.Budget
public import RotaRectangular.Core

/-! End-to-end statements for a rectangular array of input matroid bases. -/
@[expose] public section
noncomputable section
open Finset
namespace RotaRectangular

variable {m n r : ℕ} {α : Type*}

theorem analytic (hr : 0 < r) (width : 36*r ≤ m) : AnalyticStep m r := by
  intro ρ law
  have hm : 0 < m := by omega
  let P := TestSimplex (Test m r ρ)
  let x (p : P) := rowProfile ρ (demand p)
  let y (p : P) := colProfile p
  let c (p : P) := center ρ m (demand p)
  let M (p : P) := maxGap (demand p) (y p)
  have hu (p : P) : ∀ e, 0 ≤ demand p e := avg_nn (fun a : Test m r ρ => a.val.1) p
  have cu : Continuous (fun p : P => demand p) := avg_ct _
  have clc := close_continuous law.toRankLaw law.loopless
  have cx (i : Fin m) : Continuous fun p : P => x p i := by
    apply clc.comp (f := fun p : P => mask (demand p) i)
    apply continuous_pi
    intro e
    by_cases h : e.1 = i
    · simp only [mask,h,ite_true]
      exact (continuous_apply e).comp cu
    · simp [mask,h,continuous_const]
  have cy (j : Fin m) : Continuous fun p : P => y p j :=
    clc.comp (avg_ct (fun a : Test m r ρ => a.val.2 j))
  have cc : Continuous c := (center_continuous law.toRankLaw law.loopless hm).comp cu
  have hx (p : P) (i : Fin m) : FlatProfile ρ (x p i) :=
    close_flat law.toRankLaw law.loopless _
  have hy (p : P) (j : Fin m) : FlatProfile ρ (y p j) :=
    close_flat law.toRankLaw law.loopless _
  have hc (p : P) : FlatProfile ρ (c p) :=
    center_flat law.toRankLaw law.loopless hm _
  have est (p : P) := totals law hm (hu p) (hy p) (strictDeficit law p)
  obtain ⟨b,cb,positive,bd⟩ := makeScores law x y c M cx cy cc hx hy hc
    (fun p i => by
      simp only [x,row_eq law (hu p)]
      exact gapSpec (demand p) (y p) i)
    (fun p => (est p).1)
    (fun p => centerBound law hm (hu p) (hy p) (est p).2.2)
    (fun p => peakBound law hr width (hu p) (hy p) (est p).1 (est p).2.1)
  refine ⟨b,cb,fun p i e h => ?_,bd⟩
  have gap := positive p i e h
  unfold x at gap
  rw [row_eq law (hu p)] at gap
  exact support_hit (fun a : Test m r ρ => a.val.1) (fun a => a.val.2 i.2) p (i.1,e)
    ((close_ge law.toRankLaw law.loopless _ _).trans_lt gap)

/-- Theorem 1.1, indexed version. Rank fixes the cardinality, so a row
whose range is a basis cannot repeat a label. The indices distinguish copies
in different rows even when the labels coincide. -/
theorem rectangular (M : Matroid α) (π : Occ m r → α)
    (hr : 0 < r) (width : 36*r ≤ m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k))) :
    ∃ Q, Rainbow M π Q :=
  rectangularOfScores M π (by omega) width rank rows (fun pos => analytic pos width)

/-- Theorem 1.1 for an arbitrary family of finite bases of the same matroid.
Both the occurrence indexing and the rainbow decomposition are produced. -/
theorem rectangularBases (M : Matroid α) (B : Fin m → Finset α)
    (hr : 0 < r) (width : 36*r ≤ m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Occ m r → α, (∀ i, Function.Injective (fun k => π (i,k)) ∧
      Set.range (fun k => π (i,k)) = ↑(B i)) ∧ ∃ Q, Rainbow M π Q := by
  have card (i : Fin m) : (B i).card = r := by
    have e := (rows i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard,rank] at e
    exact_mod_cast e
  obtain ⟨π,enum⟩ := enumerateRows B card
  refine ⟨π,fun i => ⟨?_,enum i⟩,rectangular M π hr width rank ?_⟩
  · classical
    have eq : univ.image (fun k => π (i,k)) = B i := by
      apply coe_injective
      rw [coe_image,coe_univ,Set.image_univ,enum]
    have h := (card_image_iff (s := univ) (f := fun k => π (i,k))).mp
      (by rw [eq,card,card_univ,Fintype.card_fin])
    exact fun _ _ e => h (mem_univ _) (mem_univ _) e
  · intro i
    rw [enum]
    exact rows i

/-- Corollary 1.2, including the case of zero residual rank. The size
condition on the single common set is written without fractions. -/
theorem commonCore (M : Matroid α) (B : Fin n → Finset α) (K : Finset α)
    (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i : Set α))
    (common : ∀ i, K ⊆ B i) (large : 35*n ≤ 36*K.card) : Grid M B := by
  have size (i : Fin n) : (B i).card = n := by
    have e := (base i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard,rank] at e
    exact_mod_cast e
  by_cases hn : 0 < n
  · have le := card_le_card (common ⟨0,hn⟩)
    rw [size] at le
    have w : 36 * (n - K.card) ≤ n := by omega
    exact coreOfScores M B K base size common (Nat.sub_add_cancel le) w
      (fun hr => analytic hr w)
  have : IsEmpty (Fin n) := ⟨fun i => hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i,fun j => isEmptyElim j⟩

end RotaRectangular
