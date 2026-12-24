module

public import RotaRectangular.Packing.PairCap
public import RotaRectangular.Packing.Contractions

/-! A law-supported column process extends to a total ProposalRun by
assigning the empty draw on null paths. The extension preserves every
positive history fiber up to null paths. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular.TraceBound RotaAllocation

namespace RotaPacking

variable {E Ω κ : Type*} [DecidableEq E] [Fintype Ω] [DecidableEq κ]
  {ρ : Finset E → ℕ} {P : Law Ω} {H : ℕ → Ω → κ} {β : ℝ} {T : ℕ}

structure SupportedRun (ρ : Finset E → ℕ) (P : Law Ω) (H : ℕ → Ω → κ)
    (β : ℝ) (T : ℕ) where
  seen : ℕ → Ω → Finset E
  pool : ℕ → Ω → Finset E
  draw : ℕ → Ω → Option E
  start : ∀ a, seen 0 a = ∅
  known : ∀ t < T, ∀ a b, H t a = H t b → seen t a = seen t b ∧ pool t a = pool t b
  update : ∀ t < T, ∀ a, seen (t+1) a = (draw t a).elim (seen t a) (fun e => insert e (seen t a))
  ind : ∀ t < T, ∀ a, P.w a ≠ 0 → residual ρ (seen t a) (pool t a) = (pool t a).card
  valid : ∀ t < T, ∀ a, P.w a ≠ 0 → ∀ e, draw t a = some e → e ∈ pool t a
  rate : ∀ t < T, ∀ a e, P.localPr (fiber (H t) a) (fun b => draw t b = some e)
    ≤ β * P.weight (fiber (H t) a)

def supportedHistory (P : Law Ω) (H : ℕ → Ω → κ) (t : ℕ) (a : Ω) :=
  if P.w a = 0 then none else some (H t a)

namespace SupportedRun

variable (r : SupportedRun ρ P H β T)

def extend : ProposalRun ρ P (supportedHistory P H) β T where
  seen t a := if P.w a = 0 then ∅ else r.seen t a
  pool t a := if P.w a = 0 then ∅ else r.pool t a
  draw t a := if P.w a = 0 then none else r.draw t a
  start a := by simp [r.start]
  known t ht a b eq := by
    by_cases ha : P.w a = 0 <;> by_cases hb : P.w b = 0 <;>
      simp [supportedHistory,ha,hb] at eq ⊢
    exact r.known t ht a b eq
  update t ht a := by
    by_cases ha : P.w a = 0 <;> simp [ha,r.update t ht]
  ind t ht a := by
    by_cases ha : P.w a = 0
    · simp [ha,residual]
    · simpa [ha] using r.ind t ht a ha
  valid t ht a e h := by
    by_cases ha : P.w a = 0
    · simp [ha] at h
    · simp [ha] at h ⊢
      exact r.valid t ht a ha e h
  rate t ht a e := by
    rw [Law.localPr_eq_pr,Law.weight_eq_pr]
    by_cases ha : P.w a = 0
    · have no (b : Ω) (hit : P.w b ≠ 0) : b ∉ fiber (supportedHistory P H t) a := by
        simp [fiber,supportedHistory,hit,ha]
      have zero {E : Ω → Prop} (sub : ∀ b, E b → b ∈ fiber (supportedHistory P H t) a) :
          P.pr E = 0 := by
        refine Eq.trans ?_ (P.mean_const 0)
        exact P.mean_congr fun b hit => bit_no (fun yes => no b hit (sub b yes))
      rw [zero (fun _ h => h.1),zero (fun _ h => h),mul_zero]
    · have rate := r.rate t ht a e
      rw [Law.localPr_eq_pr,Law.weight_eq_pr] at rate
      refine le_trans (Eq.le (P.pr_eq _ _ ?_)) (rate.trans_eq ?_)
      · intro b hit
        simp [fiber,supportedHistory,hit,ha]
      · exact congrArg (β * ·) (P.pr_eq _ _ fun b hit => by simp [fiber,supportedHistory,hit,ha])

theorem extend_seen (t : ℕ) {a : Ω} (hit : P.w a ≠ 0) : r.extend.seen t a = r.seen t a := by
  simp [extend,hit]

end SupportedRun
end RotaPacking
