module
public import RotaRectangular.Main
public import RotaRectangular.Simplex
public import RotaRectangular.Parameters
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FieldSimp

/-! From compressed score budgets to simultaneous strict winners.
The finite set of active parameters is allowed to vary with the point
of the simplex. Its superlevel inequalities are *conclusions*. -/
@[expose] public section
noncomputable section
open Finset
namespace RotaRectangular

variable {C K A : Type*} [Fintype C] [Fintype K]

def Wins (T : K → ℝ) (e : K) : Prop := 0 < T e ∧ ∀ f, f ≠ e → T f < T e

/-- The inputs to the dimension count for one distribution on the tests. -/
def ScoreBudget (m r : ℕ) (b : C → K → ℝ) : Prop :=
  ∃ (n : ℕ) (s : C → ℝ) (v cost : Fin n → ℝ) (L H S : ℝ),
    (∀ i, 0 ≤ s i) ∧ (∀ j, 0 ≤ cost j) ∧
    (∀ i, 0 < s i → ∃ e, 0 < b i e) ∧
    0 < L ∧ L ≤ 5 * ∑ i, s i ∧ (∑ j, cost j) ≤ H + r*S ∧
    m*H < 6*r*L ∧ 35*m*S ≤ 37*L ∧
    ∀ a : ℝ, 0 ≤ a → ∀ i, a < s i → ∀ e,
      b i e ∈ IntermediateField.adjoin ℚ (Set.range fun j : {j // a < cost j} => v j.val)

private theorem twoTied (T : K → ℝ) (positive : ∃ e, 0 < T e)
    (no : ¬∃ e, Wins T e) :
    ∃ x y, x ≠ y ∧ 0 < T x ∧ T x = T y := by
  classical
  obtain ⟨z,hz⟩ := positive
  obtain ⟨x,_,hmax⟩ := exists_max_image univ T ⟨z,mem_univ z⟩
  have hx := hz.trans_le (hmax z (mem_univ z))
  by_contra! bad
  exact no ⟨x, hx, fun y hy => lt_of_le_of_ne (hmax y (mem_univ y))
    (Ne.symm (bad x y hy.symm hx))⟩

/-- If every positive cell tied, its pair of winners would cost at least one
parameter at every cutoff. This contradicts the scale and center bounds. -/
theorem strictWinner {m r : ℕ} (hr : 0 < r) (hw : 36*r ≤ m) (b : C → K → ℝ)
    (hb : ScoreBudget m r b)
    (x : C × K → ℝ) (hx : AlgebraicIndependent ℚ x) :
    ∃ i e, Wins (fun f => |x (i,f)| * b i f) e := by
  classical
  obtain ⟨n,s,v,cost,L,H,S,hs,hc,hpos,hL,low,budget,center,scale,hpar⟩ := hb
  let D := {i // 0 < s i}
  have eq : ∑ i : D, s i.val = ∑ i, s i := by
    change ∑ i : {i // 0 < s i}, s i.val = ∑ i, s i
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < s i) s]
    exact (add_zero _).symm.trans (congrArg (_ + ·)
      (sum_eq_zero (fun i _ => le_antisymm (not_lt.mp i.property) (hs _))).symm)
  rw [← eq] at low
  by_contra bad
  apply noTotalTie (fun i : D => s i.val) cost (fun i => i.property) hc
    (r := (r : ℝ)) (m := (m : ℝ)) (by exact_mod_cast hr) (by exact_mod_cast hw)
    hL low budget center scale
  intro a ha
  let U := {i : D // a < s i.val}
  let V := {j // a < cost j}
  have ties (i : U) : ∃ e f, e ≠ f ∧ 0 < |x (i.val.val,e)| * b i.val.val e ∧
      |x (i.val.val,e)| * b i.val.val e = |x (i.val.val,f)| * b i.val.val f := by
    obtain ⟨e,he⟩ := hpos i.val.val i.val.property
    exact twoTied (fun f => |x (i.val.val,f)| * b i.val.val f)
      ⟨e, mul_pos (abs_pos.mpr (hx.ne_zero _)) he⟩
      (fun h => bad ⟨_,h⟩)
  choose e f hne he heq using ties
  let pair (q : Bool × U) : C × K := (q.2.val.val, if q.1 then e q.2 else f q.2)
  have inj : Function.Injective pair := by
    rintro ⟨t,i⟩ ⟨u,j⟩ h
    have eqij : i = j := Subtype.ext (Subtype.ext (congrArg Prod.fst h))
    subst j
    cases t <;> cases u <;> simp [pair,hne i,(hne i).symm] at h ⊢
  have count : Fintype.card U ≤ Fintype.card V := by
    apply parameterCount x hx pair inj (fun j : V => v j.val)
    intro i
    have bp : b i.val.val (e i) ≠ 0 := right_ne_zero_of_mul (he i).ne'
    have ratio : |x (pair (true,i))| / |x (pair (false,i))| =
        b i.val.val (f i) / b i.val.val (e i) := by
      rw [div_eq_div_iff (abs_ne_zero.mpr (hx.ne_zero _)) bp, mul_comm (b _ _)]
      exact heq i
    rw [ratio]
    exact div_mem (hpar a ha _ i.property _) (hpar a ha _ i.property _)
  simpa only [U,V,Fintype.card_subtype] using count

/-- The simple open cover used for the simultaneous choice. Ties give no
permission. A finite intersection of strict inequalities is open. -/
theorem winningHits [Fintype A] [Nonempty A] {m r : ℕ}
    (hr : 0 < r) (hw : 36*r ≤ m)
    (hit : C → K → A → Prop) (b : TestSimplex A → C → K → ℝ)
    (continuous : ∀ i e, Continuous fun p => b p i e)
    (sound : ∀ p i e, 0 < b p i e → ∃ a, 0 < p.val a ∧ hit i e a)
    (budgets : ∀ p, ScoreBudget m r (b p)) :
    ∃ permit : C → K → Prop, (∀ i e f, permit i e → permit i f → e = f) ∧
      ∀ a, ∃ i e, permit i e ∧ hit i e a := by
  classical
  obtain ⟨x,hx⟩ := independentReals (C × K)
  let T (p : TestSimplex A) (i : C) (e : K) := |x (i,e)| * b p i e
  have ct (i : C) (e : K) : Continuous fun p => T p i e :=
    continuous_const.mul (continuous i e)
  have op (i : C) (e : K) : IsOpen {p | Wins (T p i) e} := by
    unfold Wins
    rw [Set.ofPred_and,Set.ofPred_forall]
    apply (isOpen_lt continuous_const (ct i e)).inter
    apply isOpen_iInter_of_finite
    intro f
    by_cases h : f ≠ e
    · simp [h]
      exact isOpen_lt (ct i f) (ct i e)
    · simp [h]
  let O (a : A) := {p | ∃ i e, Wins (T p i) e ∧ hit i e a}
  have opened (a : A) : IsOpen (O a) := by
    simp only [O, Set.ofPred_exists]
    apply isOpen_iUnion
    intro i
    apply isOpen_iUnion
    intro e
    by_cases h : hit i e a
    · simpa [h] using op i e
    · simp [h]
  have cover (p : TestSimplex A) : ∃ a, 0 < p.val a ∧ p ∈ O a := by
    obtain ⟨i,e,w⟩ := strictWinner hr hw (b p) (budgets p) x hx
    have h := pos_of_mul_pos_right w.1 (abs_nonneg _)
    obtain ⟨a,ha,hit'⟩ := sound p i e h
    exact ⟨a,ha,i,e,w,hit'⟩
  obtain ⟨p,hp⟩ := simplexOpen O opened cover
  exact ⟨fun i => Wins (T p i), fun i _ _ h k => uniqueWinner _ h.2 k.2,hp⟩

end RotaRectangular
