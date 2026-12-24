module

public import RotaRectangular.Packing.Process
public import RotaRectangular.Packing.Flats

/-! Concentration of rank under the temporary contractions, conditional
on a fixed local trajectory and fixed early marks. The independent list
of possible draws is known at the current history. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular.TraceBound

namespace RotaPacking

variable {E Ω κ : Type*} [DecidableEq E] [Fintype E] [Fintype Ω] [DecidableEq κ]
  {ρ : Finset E → ℕ} {P : Law Ω} {H : ℕ → Ω → κ} {β : ℝ} {T : ℕ}

theorem blocked_count (law : RankLaw ρ) (I A U : Finset E)
    (ind : residual ρ I A = A.card) :
    (A ∩ closure (residual ρ I) U).card ≤ ρ U := by
  let σ := residual ρ I
  have ls : RankLaw σ := residual_law law I
  have le : σ (A ∩ closure σ U) ≤ σ (closure σ U) := ls.mono inter_subset_right
  rw [indep_subset ls ind inter_subset_left,rank_closure ls] at le
  have le' : residual ρ I U ≤ ρ U := by
    have := rank_union_le law I U
    have := residual_eq law I U
    omega
  exact le.trans le'

theorem loss_token (law : RankLaw ρ) (I U : Finset E) (e : E) :
    (residual ρ I U : ℝ) - residual ρ (insert e I) U ≤
      bit (e ∈ closure (residual ρ I) U) := by
  let σ := residual ρ I
  have ls : RankLaw σ := residual_law law I
  have step : residual ρ (insert e I) U = residual σ {e} U := by
    unfold σ
    rw [residual_residual law,union_singleton]
  rw [step]
  have eq := residual_eq ls {e} U
  rw [singleton_union] at eq
  have one : σ {e} ≤ 1 := ls.bound _
  have ge : σ U ≤ σ (insert e U) := ls.mono (subset_insert _ _)
  by_cases he : e ∈ closure σ U
  · rw [bit_yes he,sub_le_iff_le_add']
    exact_mod_cast (show σ U ≤ residual σ {e} U + 1 by omega)
  · have ne : σ (insert e U) ≠ σ U := fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [bit_no he,sub_nonpos]
    exact Nat.cast_le.mpr (show σ U ≤ residual σ {e} U by omega)

/-- One fixed column during replay. The empty draw models a terminated
or padded position. The hypothesis on rates is one-token bound P16. -/
structure ProposalRun (ρ : Finset E → ℕ) (P : Law Ω) (H : ℕ → Ω → κ)
    (β : ℝ) (T : ℕ) where
  seen : ℕ → Ω → Finset E
  pool : ℕ → Ω → Finset E
  draw : ℕ → Ω → Option E
  start : ∀ a, seen 0 a = ∅
  known : ∀ t < T, ∀ a b, H t a = H t b → seen t a = seen t b ∧ pool t a = pool t b
  update : ∀ t < T, ∀ a, seen (t+1) a = (draw t a).elim (seen t a) (fun e => insert e (seen t a))
  ind : ∀ t < T, ∀ a, residual ρ (seen t a) (pool t a) = (pool t a).card
  valid : ∀ t < T, ∀ a e, draw t a = some e → e ∈ pool t a
  rate : ∀ t < T, ∀ a e, P.localPr (fiber (H t) a) (fun b => draw t b = some e)
    ≤ β * P.weight (fiber (H t) a)

namespace ProposalRun

variable (r : ProposalRun ρ P H β T)

def loss (U : Finset E) (t : ℕ) (a : Ω) : ℝ :=
  (ρ U : ℝ) - residual ρ (r.seen t a) U

omit [Fintype E] in
theorem seen_size {t : ℕ} (ht : t ≤ T) (a : Ω) : (r.seen t a).card ≤ t := by
  induction t with
  | zero => simp [r.start]
  | succ t ih =>
    have less : t < T := ht
    rw [r.update _ less a]
    cases r.draw t a with
    | none => exact (ih less.le).trans (Nat.le_succ _)
    | some e => exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih less.le) _)

theorem increment (law : RankLaw ρ) (nn : 0 ≤ β)
    (U : Finset E) {t : ℕ} (ht : t < T) (a : Ω) :
    P.localMean (fiber (H t) a)
      (fun b => Real.exp (r.loss U (t+1) b - r.loss U t b)) ≤
        Real.exp (2 * (ρ U * β)) * P.weight (fiber (H t) a) := by
  let S := fiber (H t) a
  let A := r.pool t a ∩ closure (residual ρ (r.seen t a)) U
  let event (b : Ω) := ∃ e ∈ A, r.draw t b = some e
  have bound (b : Ω) (hb : b ∈ S) : r.loss U (t+1) b - r.loss U t b ≤ bit (event b) := by
    have eq := r.known t ht b a (mem_filter.mp hb).2
    unfold loss
    rw [r.update t ht b,sub_sub_sub_cancel_left]
    cases he : r.draw t b with
    | none => simpa using bit_nn (event b)
    | some e =>
      refine (loss_token law (r.seen t b) U e).trans (bit_mono (fun hc => ?_))
      refine ⟨e,?_,he⟩
      unfold A
      rw [← eq.1,← eq.2]
      exact mem_inter.mpr ⟨r.valid t ht b e he,hc⟩
  apply P.unit_cost S _ event _ bound
  refine (P.local_union S A (fun e b => r.draw t b = some e) (fun b _ he => he)).trans ?_
  have le : A.card ≤ ρ U := blocked_count law _ _ _ (r.ind t ht a)
  calc
    _ ≤ ∑ _e ∈ A, β * P.weight S := sum_le_sum (fun e _ => r.rate t ht a e)
    _ = ((A.card : ℝ) * β) * P.weight S := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) nn) (P.weight_nn _)

omit [Fintype E] in
theorem seen_indep (law : RankLaw ρ) {t : ℕ} (ht : t ≤ T) (a : Ω) :
    ρ (r.seen t a) = (r.seen t a).card := by
  induction t with
  | zero => rw [r.start,rank_empty law,card_empty]
  | succ t ih =>
    have less : t < T := ht
    rw [r.update t less a]
    cases he : r.draw t a with
    | none => exact ih less.le
    | some e =>
      have mem := r.valid t less a e he
      have one := indep_subset (residual_law law _) (r.ind t less a)
        (singleton_subset_iff.mpr mem)
      have h := (lift_indep law (ih less.le) one).1
      rw [union_singleton] at h
      exact h

theorem loss_tail (law : RankLaw ρ) (nn : 0 ≤ β) (U : Finset E) (z : ℝ) :
    P.pr (fun a => z ≤ r.loss U T a) ≤
      Real.exp (2 * (T : ℝ) * β * ρ U - z) := by
  have start (a : Ω) : r.loss U 0 a = 0 := by
    simp [loss,r.start,residual,rank_empty law]
  have past (t : ℕ) (ht : t < T) (a b : Ω) (eq : H t a = H t b) :
      r.loss U t a = r.loss U t b := by
    unfold loss
    rw [(r.known t ht a b eq).1]
  have mgf := P.exponential H (r.loss U) (fun _ => 2 * (ρ U * β)) T start past
    (fun _ ht => r.increment law nn U ht)
  refine (P.exp_markov (f := r.loss U T) (a := z) (fun _ h => h)).trans ?_
  refine (mul_le_mul_of_nonneg_right mgf (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,sum_const,nsmul_eq_mul,card_range]
  congr 1
  ring

/-- A fixed set loses at least half its original rank with exponentially
small probability when T β ≤ 1/8. -/
theorem half_tail (law : RankLaw ρ) (nn : 0 ≤ β) (few : 8 * T * β ≤ 1)
    (U : Finset E) :
    P.pr (fun a => ρ U ≤ 2 * r.loss U T a) ≤ Real.exp (-(ρ U : ℝ) / 4) := by
  refine (P.pr_mono (B := fun a => (ρ U : ℝ) / 2 ≤ r.loss U T a)
    (fun a h => by linarith)).trans ((r.loss_tail law nn U _).trans ?_)
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right few (Nat.cast_nonneg (α := ℝ) (ρ U))]

end ProposalRun
end RotaPacking
