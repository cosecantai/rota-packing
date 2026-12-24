module
public import RotaRectangular.Estimates

/-! The peak estimate. The cross through a cell counts it exactly twice. -/
@[expose] public section
noncomputable section
open Finset
namespace RotaRectangular

variable {m r : ℕ}

private theorem cross (M : Cell m → ℝ) (h : ∀ p, 0 ≤ M p) (i j : Fin m) :
    (∑ l, M (i,l)) + (∑ k, M (k,j)) ≤ ∑ p, M p + M (i,j) := by
  have h₁ (k l : Fin m) :
      (if k = i then M (i,l) else 0) + (if l = j then M (k,j) else 0) ≤
      M (k,l) + (if k = i then if l = j then M (i,j) else 0 else 0) := by
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk,hl,h]
  have le := sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun l _ => h₁ k l
  rw [Fintype.sum_prod_type]
  simpa only [sum_add_distrib,← ite_sum_zero, sum_ite_eq',mem_univ,ite_true] using le

private theorem peakArith {m r L B X : ℝ} (hr : 1 ≤ r) (hw : 36*r ≤ m) (hp : 0 < L)
    (b : B < r*L) (h : m*(m*X) ≤ m*(L+X)+B) : 35*m*X ≤ 37*L := by
  have key : (m-1)*(m*X) < (m+r)*L := by linarith
  have hm : 0 < m - 1 := by linarith
  apply le_of_mul_le_mul_left _ hm
  have le := mul_le_mul_of_nonneg_right (show 35*(m+r) ≤ 37*(m-1) by linarith) hp.le
  linarith

theorem peakBound {ρ : Finset (Occ m r) → ℕ}
    (law : RowRank m r ρ) (hr : 0 < r) (width : 36*r ≤ m)
    {u : Occ m r → ℝ} (hu : ∀ e, 0 ≤ u e)
    {y : Fin m → Occ m r → ℝ} (hy : ∀ j, FlatProfile ρ (y j))
    (pos : 0 < ∑ p, maxGap u y p)
    (b : (∑ p, shortfall ρ u y p) < (r : ℝ) * (∑ p, maxGap u y p))
    (p : Cell m) : 35*(m : ℝ)*maxGap u y p ≤ 37 * ∑ q, maxGap u y q := by
  rcases p with ⟨i,j⟩
  by_cases h : 0 < maxGap u y (i,j)
  · obtain ⟨k,hk⟩ := (gapSpec u y (i,j)).2.2 h
    let e := (i,k)
    let M := maxGap u y
    let B := shortfall ρ u y
    have interp (a l : Fin m) : M (i,j) ≤ M (i,l) + B (a,l) + M (a,j) := by
      have d := directGap law (u := u) hy i l e
      have d' := directGap law (u := u) hy a j e
      have rev := reverseGap law.toRankLaw law.loopless (mask_nn hu a)
        (rowCuts law u a) (hy l).1 e
      have eq : rowProfile ρ u i e - y j e = M (i,j) := by
        rw [show e = (i,k) from rfl,row_eq law hu]
        exact hk
      change y l e + overlap (y l) (mask u a) ≤ rowProfile ρ u a e + value ρ (y l) at rev
      change rowProfile ρ u i e ≤ y l e + M (i,l) at d
      change rowProfile ρ u a e ≤ y j e + M (a,j) at d'
      change _ ≤ M (i,l) + (value ρ (y l) - overlap (y l) (mask u a)) + M (a,j)
      linarith only [eq,d,d',rev]
    have total := sum_le_sum (s := univ) fun a _ =>
      sum_le_sum (s := univ) fun l _ => interp a l
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at total
    have cr := mul_le_mul_of_nonneg_left (cross M (fun p => (gapSpec u y p).1) i j)
      (Nat.cast_nonneg (α := ℝ) m)
    apply peakArith (by exact_mod_cast (show 1 ≤ r from hr)) (by exact_mod_cast width) pos b
    change (m : ℝ)*(m*M (i,j)) ≤ m*((∑ p, M p)+M (i,j)) + ∑ p, B p
    rw [Fintype.sum_prod_type B]
    linarith only [total,cr]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)).trans (by positivity)

end RotaRectangular
