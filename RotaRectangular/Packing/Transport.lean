module

public import RotaRectangular.Packing.LocalPath

/-! Transport of a path law through a rowwise map. Checking the
one-step laws on supported prefixes suffices. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

theorem Law.equal_of_le {A : Type*} [Fintype A] {P Q : Law A}
    (h : ∀ x, P.w x ≤ Q.w x) : P = Q := by
  apply Law.extensional
  intro x
  apply le_antisymm (h x)
  by_contra! bad
  have low := sum_lt_sum (s:=univ) (fun y _ => h y) ⟨x,mem_univ _,bad⟩
  rw [P.total,Q.total] at low
  exact lt_irrefl _ low

namespace Seq

variable {n t : ℕ} {A B : Type*} [Inhabited A] [Inhabited B]

def translate (π : Fin n → A → B) (a : Path n A) : Path n B := fun i => π i (a i)

theorem translate_known (π : Fin n → A → B) (a : Path n A) (t : ℕ) :
    take t (translate π (take t a)) = take t (translate π a) := by
  funext i
  by_cases h : i.val < t <;> simp [take,h,translate]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem transform (K : Kernel n A) (L : Kernel n B) (π : Fin n → A → B)
    (step : ∀ a, (law K).w a ≠ 0 → ∀ i : Fin n,
      (K i.val (take i.val a)).map (π i) = L i.val (take i.val (translate π a))) :
    (law K).map (translate π) = law L := by
  apply Law.equal_of_le
  intro b
  let E (t : ℕ) (a : Path n A) (x : A) :=
    take t (translate π a) = take t b ∧ ∃ h : t < n, π ⟨t,h⟩ x = get b t
  let f (t : ℕ) (a : Path n A) (x : A) := bit (E t a x)
  let g t := (L t (take t b)).w (get b t)
  have each (t : ℕ) (ht : t < n) (a : Path n A) (ha : (law K).w a ≠ 0) :
      (K t (take t a)).mean (f t (take t a)) ≤ g t := by
    by_cases h : take t (translate π a) = take t b
    · let i : Fin n := ⟨t,ht⟩
      have eq : (K t (take t a)).map (π i) = L t (take t b) := by
        rw [← h]
        exact step a ha i
      unfold g
      rw [← eq,Law.mass_map]
      exact Law.mean_mono _ fun _ => bit_mono fun ⟨_,_,e⟩ => e
    · have no (x) : ¬ E t (take t a) x := fun yes => h ((translate_known π a t).symm.trans yes.1)
      have nn : 0 ≤ g t := Law.nn _ _
      simpa [f,no] using nn
  have bound := payoff_bound K f g (fun _ _ _ => bit_nn _) (fun _ _ => Law.nn _ _) each le_rfl
  rw [Law.mass_map]
  refine le_trans ?_ bound
  apply Law.mean_mono
  intro a
  by_cases h : translate π a = b
  · subst b
    rw [bit_yes rfl]
    apply le_of_eq
    symm
    refine prod_eq_one fun t ht => bit_yes ⟨translate_known π a t,mem_range.mp ht,?_⟩
    simp [get,mem_range.mp ht,translate]
  · rw [bit_no h]
    exact prod_nonneg fun _ _ => bit_nn _

end Seq
end RotaPacking
