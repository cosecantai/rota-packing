module

public import RotaRectangular.Packing.SwitchScale

/-! Relative and absolute bounds for prescribed assignments in arbitrary
subsets of active rows, with the ambient matching edges reindexed. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {I E Y : Type*} [Fintype I] [Fintype E] [Fintype Y] [DecidableEq E] [DecidableEq Y]
  {P : Matrix E Y ℝ} {d l k : ℕ} {B J η e p w : ℝ} {ι : I → E} {f : I → Y}

def prescribed (ι : I → E) (f : I → Y) (M : E ≃ Y) := ∀ i, M (ι i) = f i

theorem prescription (s : Stochastic P) (inj : Function.Injective ι) (f : I → Y) :
    ∃ τ : E → Y, (∀ i, τ (ι i) = f i) ∧ prescribed ι f = Frozen (univ.image ι) τ := by
  obtain ⟨M,_⟩ := s.positive
  let τ := Function.extend ι f M
  have eq (i : I) : τ (ι i) = f i := inj.extend_apply f M i
  refine ⟨τ,eq,?_⟩
  funext N
  apply propext
  constructor
  · intro h x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (h i).trans (eq i).symm
  · exact fun h i => (h _ (mem_image_of_mem ι (mem_univ i))).trans (eq i)

theorem prescribe_upper (r : Regular P B J) (a : Band B J η l d) (small : 4*η+3*B ≤ 1)
    (size : Fintype.card I ≤ l+1) (inj : Function.Injective ι) (f : I → Y) :
    (matching r.toStochastic).pr (prescribed ι f) ≤ (2*B)^(Fintype.card I) := by
  obtain ⟨τ,_,eq⟩ := prescription r.toStochastic inj f
  have h := joint_upper r a small (F:=∅) (S:=univ.image ι)
    (by simpa [card_image_of_injective _ inj] using size) (disjoint_empty_left _) τ
  have one : (matching r.toStochastic).pr (Frozen ∅ τ) = 1 := by simp [Law.pr,Frozen]
  simpa [eq,one,card_image_of_injective _ inj] using h

theorem powers (nn : 0 ≤ e) (small : (k:ℝ) * e ≤ 1) (pn : 0 ≤ p)
    (lo : (1-e)^k * p ≤ w) (hi : w ≤ (1+e)^k * p) :
    |w - p| ≤ (2*k*e) * p := by
  have lower : 1 - (k:ℝ)*e ≤ (1-e)^k := by
    by_cases zero : k = 0
    · simp [zero]
    have ke : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have le : e ≤ 1 := (le_mul_of_one_le_left nn ke).trans small
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -e by linarith) k
  have upper : (1+e)^k ≤ 1 + 2*k*e := by
    have ne : 0 ≤ (k:ℝ) * e := by positivity
    have exp := Real.abs_exp_sub_one_le (show |(k:ℝ)*e| ≤ 1 by rwa [abs_of_nonneg ne])
    rw [abs_of_nonneg ne] at exp
    refine (pow_le_pow_left₀ (by positivity) (show 1+e ≤ Real.exp e by
      linarith [Real.add_one_le_exp e]) k).trans ?_
    rw [← Real.exp_nat_mul]
    linarith [(abs_le.mp exp).2]
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right lower pn,
    mul_le_mul_of_nonneg_right upper pn,mul_nonneg (mul_nonneg (Nat.cast_nonneg k) nn) pn]

theorem prescribe_error (r : Regular P B J) (a : Band B J η l d)
    (small : 4*η+3*B ≤ 1) (size : Fintype.card I ≤ l+1)
    (cheap : Fintype.card I * (4*η+3*B) ≤ 1)
    (inj : Function.Injective ι) (distinct : Function.Injective f) :
    |(matching r.toStochastic).pr (prescribed ι f) - ∏ i, P (ι i) (f i)| ≤
      (2 * Fintype.card I * (4*η+3*B)) * ∏ i, P (ι i) (f i) := by
  obtain ⟨τ,eq,label⟩ := prescription r.toStochastic inj f
  have good : Set.InjOn τ (↑(∅ ∪ univ.image ι) : Set E) := by
    intro x hx y hy h
    simp only [empty_union,mem_coe,mem_image] at hx hy
    obtain ⟨i,_,rfl⟩ := hx
    obtain ⟨j,_,rfl⟩ := hy
    rw [eq,eq] at h
    exact congrArg ι (distinct h)
  have both := joint_edges r a small (by simpa [card_image_of_injective _ inj] using size)
    (disjoint_empty_left _) good
  have one : (matching r.toStochastic).pr (Frozen ∅ τ) = 1 := by simp [Law.pr,Frozen]
  rw [label]
  simp only [one,mul_one,empty_union,card_image_of_injective _ inj,card_univ,
    prod_image inj.injOn,eq] at both
  exact powers (by linarith [a.nn,r.bound]) cheap (prod_nonneg fun _ _ => r.nn _ _) both.1 both.2

end RotaPacking.Walk
