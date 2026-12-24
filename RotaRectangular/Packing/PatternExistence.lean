module

public import RotaRectangular.Packing.Shape

/-! Extract one active pattern from the independent hole experiment.
The selected pattern is independent of the input rank functions. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking

theorem Law.Fails.everyFin {Ω : Type*} [Fintype Ω] {P : Law Ω} {n : ℕ} {b : ℝ}
    {E : Fin n → Ω → Prop} (h : ∀ i, P.Fails b (E i)) :
    P.Fails (n*b) (fun x => ∀ i, E i x) := Law.Fails.allFin E h

namespace Design

variable {n m : ℕ} {p : Fin n → ℝ} {I : Finset (Fin n)}
  {d : Scheme n} {b z r B : ℝ}

theorem pattern_price (big : 10 ≤ z) (order : (n:ℝ) ≤ Real.exp z) (width : m ≤ n) :
    n*rare z + (n*(n*rare z) + (m*rare z + (m*(m*rare z) + m*rare z))) < 1 := by
  have y := rare_pos z
  have le := Nat.cast_le (α:=ℝ) |>.mpr width
  refine lt_of_le_of_lt ?_ (full_price big order order)
  unfold earlyPrice rowPrice
  calc
    _ ≤ n*rare z + (n*(n*rare z) + (n*rare z + (n*(n*rare z) + n*rare z))) := by gcongr
    _ ≤ _ := by
      have a := Nat.cast_nonneg (α:=ℝ) n
      have b : 0 ≤ (n:ℝ)^3 * rare z := by positivity
      have c : 0 ≤ (n:ℝ)^2 * rare z := by positivity
      linarith [mul_nonneg a y.le]

theorem Means.shape (h : Means m p I d z r b B) :
    ∃ A : Pattern n m, Shape A p I d z r B := by
  have rows := Law.Fails.everyFin h.row_bound
  have pairs := Law.Fails.everyFin fun i => Law.Fails.everyFin (h.row_pairs i)
  have cols := Law.Fails.everyFin h.col_bound
  have shared := Law.Fails.everyFin fun j => Law.Fails.everyFin (h.col_pairs j)
  have weight := Law.Fails.everyFin h.weighted_bound
  obtain ⟨W,_,hr,hp,hc,hs,hw⟩ :=
    (rows.and (pairs.and (cols.and (shared.and weight)))).choose
      (pattern_price h.log h.order h.width)
  refine ⟨active W,?_,?_,?_,?_,?_⟩
  · intro i
    rw [holes_active]
    exact hr i
  · intro i o ne
    rw [holes_active,holes_active]
    exact hp i o ne
  · intro j
    rw [early_col]
    exact hc j
  · intro j l ne
    have eq : (I ∩ col W j) ∩ (I ∩ col W l) = I ∩ (col W j ∩ col W l) := by
      ext i
      simp only [mem_inter]
      tauto
    rw [early_col,early_col,eq]
    exact hs j l ne
  · intro j
    rw [charged_sum]
    exact hw j

end Design
end RotaPacking
