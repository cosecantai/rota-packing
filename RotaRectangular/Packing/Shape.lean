module

public import RotaRectangular.Packing.PatternBounds

/-! Deterministic row and column features of the hole pattern.
The probability limits are expressed directly in terms of the
prescribed row marginals. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design

variable {n m : ℕ} {p : Fin n → ℝ} {I : Finset (Fin n)}
  {d : Scheme n} {b z r B : ℝ} {i o : Fin n} {j l : Fin m}

structure Means (m : ℕ) (p : Fin n → ℝ) (I : Finset (Fin n)) (d : Scheme n)
    (z r b B : ℝ) : Prop where
  log : 10 ≤ z
  order : (n:ℝ) ≤ Real.exp z
  width : m ≤ n
  prob : ∀ i, 0 ≤ p i ∧ p i ≤ 1
  rows : ∀ i, 160*z ≤ m*p i
  earlyMean : mass p I = r
  large : 4000000000*z ≤ r
  pos : 0 < b
  max : ∀ i, (d.h i:ℝ) ≤ b
  total : 2*(∑ i, p i * d.h i) + 8*z*b ≤ B

structure Shape (A : Pattern n m) (p : Fin n → ℝ) (I : Finset (Fin n)) (d : Scheme n)
    (z r B : ℝ) : Prop where
  rows : ∀ i, |((holesAt A i).card:ℝ) - m*p i| ≤ 1/2 * (m*p i)
  pairs : ∀ i o, i ≠ o →
    ((holesAt A i ∩ holesAt A o).card:ℝ) ≤ 2 * (m * (p i * p o)) + 8*z
  cols : ∀ j, |((early A I j).card:ℝ) - r| ≤ 1/10000 * r
  shared : ∀ j l, j ≠ l →
    ((early A I j ∩ early A I l).card:ℝ) ≤ 2 * mass (fun i => p i ^ 2) I + 8*z
  budget : within A d B

namespace Means

variable (h : Means m p I d z r b B)
include h

theorem row_bound (i : Fin n) :
    (random m h.prob).Fails (rare z)
      (fun W => |((W i).card:ℝ) - m*p i| ≤ 1/2 * (m*p i)) := by
  have large : 40*z ≤ (1/2:ℝ)^2 * mass (fun _ : Fin m => p i) univ := by
    simp only [mass,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    linarith [h.rows i]
  simpa only [hits,univ_inter,mass,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    relative_tail (row_marks h.prob m i) (fun _ => h.prob i) (subset_univ _)
      (by norm_num) (by norm_num) large (by linarith [h.log])

theorem row_pairs (i o : Fin n) :
    (random m h.prob).Fails (rare z) (fun W => i ≠ o →
      ((W i ∩ W o).card:ℝ) ≤ 2 * (m * (p i * p o)) + 8*z) := by
  by_cases ne : i ≠ o
  · have nn := (h.prob i).1
    have prob : 0 ≤ p i * p o ∧ p i * p o ≤ 1 := ⟨mul_nonneg nn (h.prob o).1,
      (mul_le_of_le_one_right nn (h.prob o).2).trans (h.prob i).2⟩
    have tail := upper_tail (z:=z) (row_pair h.prob m ne) (fun _ => prob) (subset_univ univ)
    simpa [ne,mass] using tail
  exact Law.Fails.vacuous (fun _ q => False.elim (ne q)) (rare_pos _).le

theorem col_bound (j : Fin m) :
    (random m h.prob).Fails (rare z)
      (fun W => |((I ∩ col W j).card:ℝ)-r| ≤ 1/10000 * r) := by
  have large : 40*z ≤ (1/10000:ℝ)^2 * mass p I := by
    rw [h.earlyMean]
    linarith [h.large]
  simpa only [hits,h.earlyMean] using relative_tail (column_marks h.prob j)
    h.prob (subset_univ _) (by norm_num) (by norm_num) large (by linarith [h.log])

theorem col_pairs (j l : Fin m) :
    (random m h.prob).Fails (rare z) (fun W => j ≠ l →
      ((I ∩ (col W j ∩ col W l)).card:ℝ) ≤ 2 * mass (fun i => p i ^ 2) I + 8*z) := by
  by_cases ne : j ≠ l
  · have prob (i) : 0 ≤ (p i)^2 ∧ (p i)^2 ≤ 1 := by
      obtain ⟨nn,le⟩ := h.prob i
      exact ⟨sq_nonneg _,by rw [pow_two]; exact (mul_le_of_le_one_right nn le).trans le⟩
    exact (upper_tail (z:=z) (column_pair h.prob ne) prob (subset_univ I)).weaken
      (fun _ h' _ => h')
  exact Law.Fails.vacuous (fun _ q => False.elim (ne q)) (rare_pos _).le

theorem weighted_bound (j : Fin m) :
    (random m h.prob).Fails (rare z)
      (fun W => mass (fun i => (d.h i:ℝ)) (col W j) ≤ B) := by
  have bound := weighted_tail (z:=z) (w:=fun i => (d.h i:ℝ)) (column_marks h.prob j) h.prob
    (subset_univ univ) (fun i _ => ⟨Nat.cast_nonneg _,h.max i⟩) h.pos
  exact bound.weaken fun W le => le_trans (by simpa using le) h.total

end Means
end RotaPacking.Design
