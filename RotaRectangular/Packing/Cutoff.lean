module

public import RotaRectangular.Packing.Window

/-! Clipping uniformly over token columns. A fixed cutoff suffices
when the pre-step load is exponentially small in the log parameter. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Main

structure Cutoff (z u : ℝ) (k : ℕ) : Prop where
  order : k ≤ cutOrder z
  witness : ∃ c : ℝ, 0 ≤ c ∧ 60*u*Real.exp c - c*k ≤ -90*z

variable {n m l k : ℕ} {A : Pattern n m} {ρ : Ranks n m} {S : Board n m}
  {d : Fin m → ℕ} {i o : Fin n} {b δ ε z u : ℝ}
  {Q : Law (Frame n m)}
  {X Y : Type} [Fintype X] [Fintype Y] {f : X → Fin m} {g : Y → Fin n}

theorem Cutoff.ordinary (hz : 10 ≤ z) (su : u ≤ 2) : Cutoff z u (cutOrder z) := by
  refine ⟨le_rfl,1,by norm_num,?_⟩
  have b : Real.exp 1 ≤ 3 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x:=1) (by norm_num)
    linarith [(le_abs_self _).trans h]
  unfold cutOrder
  push_cast
  linarith [Nat.le_ceil (200*z),mul_le_mul_of_nonneg_right su (Real.exp_pos 1).le]

theorem Cutoff.small (hz : 10 ≤ z) (su : u ≤ Real.exp (-z/8)) : Cutoff z u 1200 := by
  refine ⟨by unfold cutOrder; omega,z/8,by linarith,?_⟩
  have one : u * Real.exp (z/8) ≤ 1 :=
    (mul_le_mul_of_nonneg_right su (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add,show -z/8 + z/8 = 0 by ring,Real.exp_zero])
  push_cast
  linarith

theorem Cutoff.tail {Ω I : Type*} [Fintype Ω] {P : Law Ω} {D : Finset I}
    {Z : Ω → Finset I} {p : ℝ} (c : Cutoff z u k) (a : Burden P D Z p k)
    (le : D.card * p ≤ 60*u) :
    P.pr (fun x => ¬ (Z x).card ≤ k) ≤ Real.exp (-90*z) := by
  obtain ⟨t,nt,ok⟩ := c.witness
  refine (P.pr_mono (fun _ h => (lt_of_not_ge h).le)).trans
    ((a.tail nt).trans (Real.exp_le_exp.mpr ?_))
  linarith [mul_le_mul_of_nonneg_right le (Real.exp_pos t).le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) D.card) a.nn]

def within (A : Pattern n m) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (f : X → Fin m) (g : Y → Fin n) (k : ℕ) (a : Frame n m) :=
  ∀ y, (deleted A ρ S i o f (g y) a).card ≤ k

theorem Field.safe (r : Field A ρ S d i Q b δ ε l)
    (hz : 10 ≤ z) (depth : cutOrder z ≤ l) (c : Cutoff z u k)
    (inj : Function.Injective f) (sz : (Fintype.card Y:ℝ) ≤ Real.exp z)
    (cols : ∀ y, ∑ x, value S o (f x) (g y) ≤ u) :
    Q.pr (fun a => ¬ within A ρ S i o f g k a) ≤ exceptional z := by
  let E (y : Y) (a : Frame n m) := ¬ (deleted A ρ S i o f (g y) a).card ≤ k
  have one (y : Y) (_ : y ∈ univ) : Q.pr (E y) ≤ Real.exp (-90*z) := by
    have h := r.column o inj (g y) ((c.order.trans depth).trans (Nat.le_succ _))
    apply c.tail h
    exact (r.load_size (D:=candidates S o f (g y)) (g:=fun _ => g y)
      (fun _ hx => (mem_filter.mp hx).2)).trans (mul_le_mul_of_nonneg_left (cols y) (by norm_num))
  have cover (a) (h : ¬ within A ρ S i o f g k a) : ∃ y ∈ univ, E y a := by
    unfold within at h
    obtain ⟨y,hy⟩ := not_forall.mp h
    exact ⟨y,mem_univ _,hy⟩
  refine (Q.union_bound univ E cover).trans ((sum_le_sum one).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right sz (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,exceptional,Real.exp_le_exp]
  linarith

end RotaPacking.Main
