module

public import RotaRectangular.Packing.LocalPath
public import RotaRectangular.Packing.Moment

/-! Counting t-tuples in row intersections and pairs of columns.
The comparison error is charged once per tuple. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq

namespace RotaPacking

namespace Tuples

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
  {D : Finset I} {L : Ω → Finset I} {t : ℕ} {a p : ℝ}
  {P : Law Ω} {A : Ω → Prop}

theorem absolute_tail (pa : 0 < a) (np : 0 ≤ p)
    (mass : ∀ ω, P.w ω ≠ 0 → A ω → L ω ⊆ D ∧ a + t ≤ (L ω).card)
    (upper : ∀ U ⊆ D, U.card = t → P.pr (fun ω => A ω ∧ U ⊆ L ω) ≤ p) :
    P.pr A ≤ (D.card / a)^t * p := by
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos pa t),mul_comm]
  refine labelled_tail (L:=L) (c:=fun _ => id) pa.le zero_le_one np ?_ ?_
  · intro ω hit h
    exact ⟨(mass ω hit h).1,identity _,by rw [mul_one]; exact (mass ω hit h).2⟩
  · intro f inside inj
    have sub : univ.image f ⊆ D := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact inside i
    refine (P.pr_mono ?_).trans (upper _ sub (by simp [card_image_of_injective _ inj]))
    rintro ω ⟨h,fit⟩
    refine ⟨h,?_⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (fit.2 i).1

end Tuples

namespace Main.Local

variable {n m k t : ℕ} {p : Run n m} {r b : ℝ}
  {T : Finset (Fin m)} {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}

def common (p : Run n m) (o : Fin n) (x : Fin n) (T : Finset (Fin m)) (a : Log n m) :=
  T.filter (fun j => x ∈ (p.board a n j).live o)

def commonTokens (p : Run n m) (o : Fin n) (T : Finset (Fin m)) (a : Log n m) :=
  univ.filter (fun x => ∀ j ∈ T, x ∈ (p.board a n j).live o)

def onSet (T : Finset (Fin m)) (S : Finset (Fin n)) (j : Fin m) :=
  if j ∈ T then S else ∅

theorem onSet_card (T : Finset (Fin m)) (S : Finset (Fin n)) :
    ∑ j, (onSet T S j).card = T.card * S.card := by
  simp [onSet,apply_ite Finset.card]

theorem onSet_size (T : Finset (Fin m)) {S : Finset (Fin n)}
    (small : S.card ≤ k) (j : Fin m) : (onSet T S j).card ≤ k := by
  unfold onSet
  split <;> simp [small]

variable (w : Calibrated p q P) (s : Scale p q k δ)
  (height : Heights p.A r) (cost : costSmall p k)
include w s height cost

theorem common_tail (o x : Fin n) (T : Finset (Fin m)) (many : 1 ≤ t)
    (few : t ≤ k) (big : (t:ℝ) ≤ b) :
    p.P.pr (fun a => p.Success a ∧ 2*b < (common p o x T a).card) ≤
      (T.card / b)^t * (4 * (2*r/n)^t + Real.exp (-(p.z^3)/2)) := by
  have rp := height.pos
  have bp : 0 < b := lt_of_lt_of_le (by exact_mod_cast (show 0 < t by omega)) big
  refine Tuples.absolute_tail (L:=common p o x T) bp (by positivity) ?_ ?_
  · intro a _ h
    exact ⟨filter_subset _ _,by linarith [h.2]⟩
  intro U _ eq
  have bound := actual w s (show U.card ≤ k by omega) height cost o
    (Y:=onSet U {x}) (fun _ h => ite_eq_right h) (onSet_size _ (by simp; omega))
  rw [onSet_card,eq,card_singleton,mul_one] at bound
  refine (p.P.pr_mono ?_).trans bound
  rintro a ⟨⟨ok,_⟩,hit⟩
  refine ⟨ok,fun j => ?_⟩
  by_cases yes : j ∈ U
  · simpa [onSet,yes] using (mem_filter.mp (hit yes)).2
  · simp [onSet,yes]

theorem tokens_tail (o : Fin n) (short : T.card ≤ k) (few : t ≤ k)
    (bp : 0 < b) :
    (law (refKernel p P T)).pr (fun a => b + t < (commonTokens p o T a).card) ≤
      (n / b)^t * (2 * (2*r/n)^(T.card*t)) := by
  have rp := height.pos
  let Q := law (refKernel p P T)
  have eq : (n:ℝ) / b = ((univ : Finset (Fin n)).card:ℝ) / b := by simp
  rw [eq]
  refine Tuples.absolute_tail (L:=commonTokens p o T) bp (by positivity) ?_ ?_
  · intro a _ h
    exact ⟨subset_univ _,h.le⟩
  intro U _ eq
  have bound := survival w s short height cost o
    (Y:=onSet T U) (fun _ h => ite_eq_right h) (onSet_size _ (by omega))
  rw [onSet_card,eq] at bound
  refine (Q.pr_mono ?_).trans bound
  rintro a ⟨_,hit⟩ j
  by_cases yes : j ∈ T
  · rw [onSet,ite_eq_left yes]
    exact fun x hx => (mem_filter.mp (hit hx)).2 j yes
  · simp [onSet,yes]

end Main.Local
end RotaPacking
