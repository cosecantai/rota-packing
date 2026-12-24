module

public import RotaRectangular.Packing.ColumnFailure

/-! Endpoint token loads give P11 for all marked early lists.
The membership estimate is valid for unmarked tokens as well. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Main RotaPacking.Main.Local RotaPacking.Column

namespace RotaPacking.Late

variable {n m c : ℕ} {p : Run n m} {b : Log n m} {I : Finset (Fin n)}
  {i y : Fin n} {r : ℝ} {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ}

def loadCeiling (p : Run n m) (r : ℝ) (i : Fin n) :=
  1001/1000*r*(Main.density p.A i + Main.deviation p.c p.z (p.b n) (Main.density p.A i))

def frequencyGood (p : Run n m) (I : Finset (Fin n)) (c : ℕ) (b : Log n m) :=
  ∀ e, frequency (allTokens (markedBases p I b)) e ≤ c

theorem common_sum (p : Run n m) (i y : Fin n) (S : Finset (Fin m)) (b : Log n m) :
    ((common p i y S b).card : ℝ) = ∑ j : ↥S, bit (y ∈ (p.board b n j.val).live i) := by
  rw [show (univ : Finset ↥S) = S.attach from rfl,
    sum_attach S (fun j => bit (y ∈ (p.board b n j).live i))]
  have eq (j : Fin m) : bit (y ∈ (p.board b n j).live i) =
      if y ∈ (p.board b n j).live i then (1:ℝ) else 0 := by
    by_cases yes : y ∈ (p.board b n j).live i <;> simp [yes]
  simp_rw [eq]
  rw [sum_boole]
  rfl

theorem common_tokens (p : Run n m) (I : Finset (Fin n)) (b : Log n m) (i y : Fin n) :
    frequency (allTokens (markedBases p I b)) (i,y) ≤
      (common p i y (holesAt p.A i) b).card := by
  apply card_le_card
  intro j hj
  obtain ⟨hi,live,_⟩ := mem_marked_bases.mp (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨(mem_early.mp hi).2,live⟩

theorem early_only (p : Run n m) (I : Finset (Fin n)) (b : Log n m) (i y : Fin n)
    (hi : i ∉ I) : frequency (allTokens (markedBases p I b)) (i,y) = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun j hj =>
    hi (mem_early.mp (mem_marked_bases.mp (mem_filter.mp hj).2).1).1

variable (w : Calibrated p q P) (height : Heights p.A r)
include w height

theorem endpoint (ok : p.Success b)
    (good : p.stable (p.b n) n (holesAt p.A i) i y b) :
    ((common p i y (holesAt p.A i) b).card:ℝ) ≤ loadCeiling p r i := by
  have eq (j : Fin m) : bit (y ∈ (p.board b n j).live i) ≤
      1001/1000*r*value (p.board b n) i j y := by
    have v := ok.played.valid w.rows j
    have sz : ((p.board b n j).live i).card = degree p.A n j := v.size i
    have dp : 0 < (degree p.A n j:ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) height.pos) (height.low j)
    by_cases yes : y ∈ (p.board b n j).live i
    · simp only [value,weights,of_apply,yes,bit_yes,one_mul,sz]
      rw [← div_eq_mul_inv,le_div_iff₀ dp,one_mul]
      exact height.high j
    · simp [value,weights,yes]
  have up := (abs_le.mp (good n le_rfl ok.history)).2
  rw [common_sum]
  refine (sum_le_sum (fun j _ => eq j.val)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp up)
    (mul_nonneg (by norm_num) height.pos.le)

theorem frequency_tail (pay : ∀ i ∈ I, loadCeiling p r i ≤ c) :
    p.P.pr (fun b => p.Success b ∧ ¬ frequencyGood p I c b) ≤
      (n:ℝ)^2 * ((n+1:ℝ)*failure p.z) := by
  let E (e : Token n) := fun b => ¬ p.stable (p.b n) n (holesAt p.A e.1) e.1 e.2 b
  refine (p.P.union_bound univ E ?_).trans ((sum_le_sum (fun e _ =>
    Run.stable_tail (w.horizon n le_rfl) (holesAt p.A e.1) e.1 e.2)).trans_eq ?_)
  · rintro b ⟨ok,bad⟩
    unfold frequencyGood at bad
    push Not at bad
    obtain ⟨⟨i,y⟩,lt⟩ := bad
    refine ⟨(i,y),mem_univ _,fun h => ?_⟩
    by_cases hi : i ∈ I
    · exact lt.not_ge ((common_tokens p I b i y).trans (Nat.cast_le (α:=ℝ) |>.mp
        ((endpoint w height ok h).trans (pay i hi))))
    · rw [early_only p I b i y hi] at lt
      omega
  · simp [Token,Fintype.card_prod,pow_two]

end RotaPacking.Late
