module

public import RotaRectangular.Packing.LocalAvoid

/-! P13 for a fixed row and different prescribed token sets at each
selected column. It is valid even for target cells played in the main
stage, since all remaining bases continue to be updated. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.LocalDraw

namespace RotaPacking.Main.Local

variable {n m k : ℕ} {p : Run n m} {a : Log n m} {o : Fin n} {r : ℝ}
  {T : Finset (Fin m)} {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}
  {Y : Fin m → Finset (Fin n)}

def final (p : Run n m) (o : Fin n) (Y : Fin m → Finset (Fin n)) (a : Log n m) :=
  kept (p.board a n) o Y

def costSmall (p : Run n m) (k : ℕ) := ∑ t ∈ range n, survivalCost p k t ≤ 3/5

theorem final_project (h : p.Success a) (sub : ∀ j ∉ T, Y j = ∅) (yes : final p o Y a) :
    final p o Y (project p.A T a) := by
  intro j
  by_cases hj : j ∈ T
  · rw [Run.board,projected h.played hj]
    exact yes j
  · rw [sub _ hj]
    exact empty_subset _

theorem positive (o : Fin n) (height : Heights p.A r) (T : Finset (Fin m))
    (t : ℕ) (ht : t ≤ n) (j : Fin m) : 0 < degree (focus p.A T) t j := by
  rcases lt_or_eq_of_le ht with lt|rfl
  · exact (Nat.sub_pos_of_lt lt).trans_le (degree_ge _ _ _)
  by_cases hj : j ∈ T
  · rw [degree_eq p.A _ hj]
    have h := lt_of_lt_of_le (mul_pos (by norm_num) height.pos) (height.low j)
    exact_mod_cast h
  · simpa [degree,focus,hj] using o.isLt.pos

theorem scale_upper (height : Heights p.A r) (sub : ∀ j ∉ T, Y j = ∅) :
    scale (degree (focus p.A T) 0) (degree (focus p.A T) n) (count Y) ≤
      (2*r/n)^(∑ j, (Y j).card) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  have rp := height.pos
  apply prod_le_prod₀
  · exact fun _ _ => by positivity
  intro j _
  by_cases hj : j ∈ T
  · apply pow_le_pow_left₀ (by positivity)
    rw [degree_eq p.A _ hj,show degree (focus p.A T) 0 j = n by simp [degree]]
    exact div_le_div_of_nonneg_right (by linarith [height.high j]) (Nat.cast_nonneg _)
  · simp [count,sub _ hj]

variable (w : Calibrated p q P) (s : Scale p q k δ) (short : T.card ≤ k)
include w s short

theorem exact_path (height : Heights p.A r) (o : Fin n) (small : ∀ j, (Y j).card ≤ k) :
    (law (refKernel p P T)).pr (final p o Y) ≤
      Real.exp (∑ t ∈ range n, survivalCost p k t) *
      scale (degree (focus p.A T) 0) (degree (focus p.A T) n) (count Y) := by
  let test : Command n (Frame n m) Prop := fun t a x =>
    if h : t < n then stay p o Y ⟨t,h⟩ a x else True
  refine path (refKernel p P T) _ _ (positive o height T) (survivalCost p k) test ?_ _ ?_
  · intro t ht a hit
    let i : Fin n := ⟨t,ht⟩
    have ok := played w s short hit t
    have e : test t (Seq.take t a) = stay p o Y i a := by
      funext x
      simp [test,stay,ht,i]
    have eq : lists p T i (Seq.take t a) = lists p T i a := by
      change lists p T i (Seq.take i.val a) = _
      rw [lists,lists,p.board_take]
    change (refKernel p P T i.val _).pr _ ≤ _
    rw [ref_at,e,eq]
    exact survive_step w s short small o (i:=i) ok
  · intro a _ yes t ht
    simpa [test,ht,Seq.get] using stays p yes ⟨t,ht⟩

theorem survival (height : Heights p.A r) (cost : costSmall p k) (o : Fin n)
    (sub : ∀ j ∉ T, Y j = ∅) (small : ∀ j, (Y j).card ≤ k) :
    (law (refKernel p P T)).pr (final p o Y) ≤
      2 * (2*r/n)^(∑ j, (Y j).card) := by
  refine (exact_path w s short height o small).trans ?_
  exact mul_le_mul ((Real.exp_le_exp.mpr cost).trans Likelihood.exp_three_fifths)
    (scale_upper height sub) (scale_nn ..) (by norm_num)

theorem actual (height : Heights p.A r) (cost : costSmall p k) (o : Fin n)
    (sub : ∀ j ∉ T, Y j = ∅) (small : ∀ j, (Y j).card ≤ k) :
    p.P.pr (fun a => p.Success a ∧ final p o Y a) ≤
      4 * (2*r/n)^(∑ j, (Y j).card) + Real.exp (-(p.z^3)/2) := by
  have cmp := compare_local w s short (fun a => p.Success a ∧ final p o Y a)
    (final p o Y) (fun _ _ yes => ⟨yes.1,final_project yes.1 sub yes.2⟩)
  exact cmp.trans (by linarith [survival w s short height cost o sub small])

end RotaPacking.Main.Local
