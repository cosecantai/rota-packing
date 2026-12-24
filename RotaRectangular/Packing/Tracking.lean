module

public import RotaRectangular.Packing.RectPaths
public import RotaRectangular.Packing.PathBound

/-! Concentration for an observable on a subinterval. A predictable
guard switches the increment off before the interval and whenever the
local assumptions fail. The exceptional clipping probability is paid
only once per step. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound

namespace RotaPacking

theorem Law.pr_support {Ω : Type*} [Fintype Ω] (P : Law Ω) {U V : Ω → Prop}
    (h : ∀ a, P.w a ≠ 0 → U a → V a) : P.pr U ≤ P.pr V :=
  P.mean_le fun a ha => bit_mono (h a ha)

namespace Seq

variable {A B : Type*} [Inhabited A] [Fintype A] [DecidableEq A]
  {n T s : ℕ} {K : Kernel n A} {γ : ℝ}

abbrev Check (n : ℕ) (A : Type*) := Fin n → Path n A → Prop
abbrev Acts (n : ℕ) (A B : Type*) := Fin n → Path n A → A → B

def stopped [Zero B] (s : ℕ) (H : Check n A) (D : Acts n A B) : Command n A B := by
  classical
  exact fun t a => if h : t < n then
    if s ≤ t ∧ H ⟨t,h⟩ a then D ⟨t,h⟩ a else 0 else 0

def omitted (s : ℕ) (H : Check n A) (G : Acts n A Prop) : Command n A Prop :=
  fun t a x => ∃ h : t < n, s ≤ t ∧ H ⟨t,h⟩ a ∧ ¬ G ⟨t,h⟩ a x

theorem local_support {a : Path n A} (ha : (law K).w a ≠ 0) (i : Fin n) :
    (K i.val (take i.val a)).w (a i) ≠ 0 := by
  intro zero
  apply ha
  exact prod_eq_zero (mem_range.mpr i.isLt) (by simpa [get] using zero)

theorem step_bad (K : Kernel n A) (E : Command n A Prop)
    {t : ℕ} (ht : t < n) (bound : ∀ a, (K t a).pr (E t a) ≤ γ) :
    (law K).pr (fun a => read E t a) ≤ γ := by
  refine (average_step K ht (fun a x => bit (E t a x))).trans ?_
  exact le_trans ((law K).mean_mono (fun a => bound _)) (le_of_eq ((law K).mean_const _))

theorem steps_bad (K : Kernel n A) (E : Command n A Prop)
    (ht : T ≤ n) (bound : ∀ t < T, ∀ a, (K t a).pr (E t a) ≤ γ) :
    (law K).pr (fun a => ∃ t < T, read E t a) ≤ T*γ := by
  refine ((law K).union_bound (range T) (read E)
    (fun _ h => by obtain ⟨t,h1,h2⟩ := h; exact ⟨t,mem_range.mpr h1,h2⟩)).trans ?_
  exact (sum_le_sum (fun t h => step_bad K E ((mem_range.mp h).trans_le ht)
    (bound _ (mem_range.mp h)))).trans_eq (by simp)

structure Track [AddCommGroup B] (K : Kernel n A) (s T : ℕ) (U : Path n A → Prop)
    (F : Path n A → ℕ → B) (H : Check n A) (G : Acts n A Prop)
    (D : Acts n A B) (γ : ℝ) : Prop where
  start : s ≤ T
  finish : T ≤ n
  nn : 0 ≤ γ
  rare : ∀ i : Fin n, i.val < T → s ≤ i.val → ∀ a, H i a →
    (K i.val a).pr (fun x => ¬ G i a x) ≤ γ
  active : ∀ a, (law K).w a ≠ 0 → U a → ∀ i : Fin n, i.val < T → s ≤ i.val →
    H i (take i.val a)
  step : ∀ a, (law K).w a ≠ 0 → U a → ∀ i : Fin n, i.val < T → s ≤ i.val →
    G i (take i.val a) (a i) → D i (take i.val a) (a i) = F a (i.val+1) - F a i.val

namespace Track

variable [AddCommGroup B] {U : Path n A → Prop} {F : Path n A → ℕ → B}
  {H : Check n A} {G : Acts n A Prop} {D : Acts n A B}
  (w : Track K s T U F H G D γ)
include w

theorem skip :
    (law K).pr (fun a => ∃ t < T, read (omitted s H G) t a) ≤ T*γ := by
  apply steps_bad K _ w.finish
  intro t ht a
  let i : Fin n := ⟨t,ht.trans_le w.finish⟩
  by_cases ok : s ≤ t ∧ H i a
  · exact ((K t a).pr_mono (fun x h => by obtain ⟨_,_,_,v⟩ := h; exact v)).trans
      (w.rare i ht ok.1 a ok.2)
  · have no (x) : ¬ omitted s H G t a x := fun ⟨_,p,q,_⟩ => ok ⟨p,q⟩
    simpa [Law.pr,no] using w.nn

theorem telescopes (a : Path n A) (ha : (law K).w a ≠ 0) (yes : U a)
    (no : ¬ ∃ t < T, read (omitted s H G) t a) :
    cum (stopped s H D) T a = F a T - F a s := by
  classical
  have total (t : ℕ) (ht : t ≤ T) :
      cum (stopped s H D) t a = F a (max t s) - F a s := by
    induction t with
    | zero => simp
    | succ t ih =>
      let i : Fin n := ⟨t,ht.trans w.finish⟩
      have lt : t < n := i.isLt
      rw [cum_succ,ih (by omega)]
      by_cases early : s ≤ t
      · have active := w.active a ha yes i ht early
        have good : G i (take t a) (a i) :=
          funBad a i (by exact ht) early active no
        have e : read (stopped s H D) t a = D i (take t a) (a i) := by
          change H ⟨t,lt⟩ (take t a) at active
          simp [read,stopped,lt,early,active,get,i]
        rw [e,w.step a ha yes i ht early good,max_eq_left early,max_eq_left (by omega)]
        change F a t - F a s + (F a (t+1) - F a t) = _
        abel
      · have e : read (stopped s H D) t a = 0 := by simp [read,stopped,lt,early]
        rw [e,add_zero,max_eq_right (by omega),max_eq_right (by omega)]
  simpa [max_eq_left w.start] using total T le_rfl
where
  funBad (a : Path n A) (i : Fin n) (ht : i.val < T) (early : s ≤ i.val)
      (active : H i (take i.val a)) (no : ¬ ∃ t < T, read (omitted s H G) t a) :
      G i (take i.val a) (a i) := by
    by_contra bad
    exact no ⟨i.val,ht,i.isLt,early,active,by simpa [get] using bad⟩

theorem transfer (bad : B → Prop) {p : ℝ}
    (tail : (law K).pr (fun a => bad (cum (stopped s H D) T a)) ≤ p) :
    (law K).pr (fun a => U a ∧ bad (F a T - F a s)) ≤ T*γ+p := by
  let E (a) := ∃ t < T, read (omitted s H G) t a
  let B' (a) := bad (cum (stopped s H D) T a)
  refine ((law K).pr_support (V:=fun a => E a ∨ B' a) ?_).trans
    (((law K).union_two (fun _ h => h)).trans (add_le_add w.skip tail))
  intro a ha yes
  by_cases h : E a
  · exact Or.inl h
  · exact Or.inr (by unfold B'; rw [w.telescopes a ha yes.1 h]; exact yes.2)

end Track
end Seq
end RotaPacking
