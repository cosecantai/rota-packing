module

public import RotaRectangular.Packing.Drift
public import RotaRectangular.Packing.Variance

/-! Joint deletion probabilities for either orientation. A fixed token
can disappear in several columns, while any single column loses at most
one token in the target row. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Column

namespace RotaPacking.Main

variable {n m l : ℕ} {A : Pattern n m} {ρ : Ranks n m} {S : Board n m}
  {d : Fin m → ℕ} {i o : Fin n} {b δ ε : ℝ}
  {Q : Law (Frame n m)} {a : Frame n m} {j : Fin m} {y : Fin n}
  {X Y : Type} [Fintype X] [Fintype Y] {f : X → Fin m} {g : Y → Fin n}

def candidates (S : Board n m) (o : Fin n) (f : X → Fin m) (y : Fin n) :=
  univ.filter (fun x => y ∈ (S (f x)).live o)

def deleted (A : Pattern n m) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (f : X → Fin m) (y : Fin n) (a : Frame n m) : Finset X := by
  classical
  exact univ.filter (fun x => trigger A ρ S i o a (f x) y)

def removed (A : Pattern n m) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (j : Fin m) (g : Y → Fin n) (a : Frame n m) : Finset Y := by
  classical
  exact univ.filter (fun y => trigger A ρ S i o a j (g y))

@[simp] theorem deleted_iff (x : X) :
    x ∈ deleted A ρ S i o f y a ↔ trigger A ρ S i o a (f x) y := by simp [deleted]

@[simp] theorem removed_iff (z : Y) :
    z ∈ removed A ρ S i o j g a ↔ trigger A ρ S i o a j (g z) := by simp [removed]

namespace Field

variable (r : Field A ρ S d i Q b δ ε l)
include r

theorem joint (o : Fin n) (inj : Function.Injective f) (y : Fin n)
    (sz : Fintype.card X ≤ l+1) :
    Q.pr (fun a => ∀ x, trigger A ρ S i o a (f x) y) ≤ (20/b)^(Fintype.card X) := by
  by_cases active : ∀ x, f x ∈ A i
  · exact (Q.pr_mono (fun _ yes x => (yes x).2.2)).trans (r.rate.joint f inj active _ sz)
  · have never (a) : ¬ ∀ x, trigger A ρ S i o a (f x) y :=
      fun yes => active (fun x => (yes x).1)
    have p := r.pos
    simp [Law.pr,never]
    positivity

theorem single (o : Fin n) (j : Fin m) (y : Fin n) :
    Q.pr (fun a => trigger A ρ S i o a j y) ≤ 20/b := by
  simpa using r.joint o (f:=fun _ : Unit => j) (fun _ _ _ => Subsingleton.elim ..) y (by simp)

theorem coarse (o : Fin n) (j : Fin m) (y : Fin n) :
    Q.pr (fun a => trigger A ρ S i o a j y) ≤ 60 * value S o j y := by
  by_cases hy : y ∈ (S j).live o
  · refine (r.single o j y).trans ?_
    rw [div_le_iff₀ r.pos]
    linarith [r.live_lower hy]
  · simp [trigger,hy,value,weights,Law.pr]

theorem pair (enough : 1 ≤ l) (o : Fin n) {k : Fin m} (ne : j ≠ k) (y : Fin n) :
    Q.pr (fun a => trigger A ρ S i o a j y ∧ trigger A ρ S i o a k y) ≤
      3600 * value S o j y * value S o k y := by
  by_cases hy : y ∈ (S j).live o ∧ y ∈ (S k).live o
  · let v (x : Bool) := if x then j else k
    have inj : Function.Injective v := by
      intro x x' eq
      cases x <;> cases x' <;> simp_all [v,Ne.symm ne]
    have p := r.joint o inj y (by simp; omega)
    have c : Q.pr (fun a => trigger A ρ S i o a j y ∧ trigger A ρ S i o a k y) ≤
        (20/b)^2 := by simpa [Bool.forall_bool,v,and_comm] using p
    have h := r.pos
    have each (x : Fin m) (hx : y ∈ (S x).live o) : 20/b ≤ 60 * value S o x y := by
      rw [div_le_iff₀ h]
      linarith [r.live_lower hx]
    rw [sq] at c
    exact c.trans ((mul_le_mul (each j hy.1) (each k hy.2) (by positivity)
      (mul_nonneg (by norm_num) (value_nn ..))).trans_eq (by ring))
  · have no (a) : ¬ (trigger A ρ S i o a j y ∧ trigger A ρ S i o a k y) :=
      fun e => hy ⟨e.1.2.1,e.2.2.1⟩
    simpa [Law.pr,no] using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3600)
      (value_nn S o j y)) (value_nn S o k y)

theorem column (o : Fin n) (inj : Function.Injective f) (y : Fin n)
    {k : ℕ} (short : k ≤ l+1) :
    Burden Q (candidates S o f y) (deleted A ρ S i o f y) (20/b) k := by
  have p := r.pos
  refine ⟨by positivity,fun a x hx => mem_filter.mpr
    ⟨mem_univ _,((deleted_iff x).mp hx).2.1⟩,?_⟩
  intro T _ sz
  have j := r.joint o (f:=fun x : ↥T => f x) (inj.comp Subtype.val_injective) y
    (by simpa using sz.trans short)
  rw [Fintype.card_coe] at j
  refine le_trans (Q.pr_mono ?_) j
  exact fun _ h x => (deleted_iff _).mp (h x.property)

omit [Fintype X] in
theorem one_loss (o : Fin n) (j : Fin m) (inj : Function.Injective g) (a : Frame n m) :
    (removed A ρ S i o j g a).card ≤ 1 := by
  exact card_le_one.mpr fun _ hy _ hz =>
    inj (r.unique a ((removed_iff _).mp hy) ((removed_iff _).mp hz))

theorem row (o : Fin n) (j : Fin m) (g : Y → Fin n) :
    Burden Q (univ.filter (fun z => g z ∈ (S j).live o))
      (removed A ρ S i o j g) (20/b) 1 := by
  have p := r.pos
  refine ⟨by positivity,fun a y hy => mem_filter.mpr
    ⟨mem_univ _,((removed_iff y).mp hy).2.1⟩,?_⟩
  intro T _ sz
  rcases (Nat.eq_zero_or_pos T.card) with e|e
  · rw [e,pow_zero]; exact Q.pr_le_one _
  obtain ⟨x,rfl⟩ := card_eq_one.mp (le_antisymm sz e)
  simpa using r.single o j (g x)

end Field
end RotaPacking.Main
