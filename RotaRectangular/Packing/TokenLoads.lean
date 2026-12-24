module

public import RotaRectangular.Packing.Tolerance

/-! P5 at a fixed target scale. The bootstrap uses the same terminal
cap for every earlier time and removes the cap from the final event. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Column

namespace RotaPacking.Main

variable {n m T t l : ℕ} {b ε : ℕ → ℝ} {z B c : ℝ}

theorem Window.shorten (w : Window n T b ε z c B l) (le : t ≤ T) :
    Window n t b ε z c B l := by
  refine ⟨le.trans w.end_time,w.log,w.order,w.depth,w.coefficient,w.rank,
    fun i hi => w.lower i (hi.trans_le le),?_,fun i hi => w.tiny i (hi.trans_le le),
    fun i hi => w.cost i (hi.trans_le le)⟩
  exact (sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => sq_nonneg _)).trans w.decay

structure Horizon (n m T : ℕ) (b ε : ℕ → ℝ) (z c B : ℝ) (l : ℕ)
    : Prop extends Window n T b ε z c B l where
  width : m ≤ n
  large : z^3 ≤ B
  small : deviation c z B 1 ≤ 1

def fraction (n : ℕ) (U : Finset (Fin m)) := (U.card:ℝ)/n

theorem fraction_nn (n : ℕ) (U : Finset (Fin m)) : 0 ≤ fraction n U := by
  unfold fraction; positivity

theorem fraction_le (h : m ≤ n) (U : Finset (Fin m)) : fraction n U ≤ 1 := by
  have le : U.card ≤ n := (card_le_univ _).trans (by simpa using h)
  exact div_le_one_of_le₀ (Nat.cast_le.mpr le) (by positivity)

namespace Run

variable {p : Run n m} {a : Log n m} {o y : Fin n} {U : Finset (Fin m)}

abbrev RegularTime (p : Run n m) (T : ℕ) (B : ℝ) := Horizon n m T p.b p.ε p.z p.c B p.l

def amount (p : Run n m) (U : Finset (Fin m)) (o y : Fin n) (a : Log n m) (t : ℕ) :=
  ∑ j : ↥U, value (p.board a t) o j.val y

@[simp] theorem board_zero (p : Run n m) (a : Log n m) :
    p.board a 0 = fun _ => Column.empty n := rfl

@[simp] theorem value_empty (o : Fin n) (j : Fin m) (y : Fin n) :
    value (fun _ => Column.empty n) o j y = (n:ℝ)⁻¹ := by
  simp [value,weights,Column.empty]

@[simp] theorem amount_zero (p : Run n m) (a : Log n m)
    (U : Finset (Fin m)) (o y : Fin n) :
    p.amount U o y a 0 = fraction n U := by
  simp [amount,fraction,div_eq_mul_inv]

theorem amount_nn (p : Run n m) (U : Finset (Fin m)) (o y : Fin n)
    (a : Log n m) (t : ℕ) : 0 ≤ p.amount U o y a t :=
  sum_nonneg fun _ _ => value_nn ..

theorem amount_le (h : |p.amount U o y a t - fraction n U| ≤ deviation p.c p.z B (fraction n U)) :
    p.amount U o y a t ≤ guard p.c p.z B (fraction n U) := by
  unfold guard; linarith [(abs_le.mp h).2]

def stable (p : Run n m) (B : ℝ) (T : ℕ) (U : Finset (Fin m)) (o y : Fin n)
    (a : Log n m) :=
  ∀ t ≤ T, p.history t a →
    |p.amount U o y a t - fraction n U| ≤ deviation p.c p.z B (fraction n U)

theorem guard_small (w : p.RegularTime T B) (U : Finset (Fin m)) :
    guard p.c p.z B (fraction n U) ≤ 2 := by
  have h := fraction_le w.width U
  unfold guard
  linarith [(deviation_le w.pos.le w.rank h).trans w.small]

theorem stable_tail (w : p.RegularTime T B) (U : Finset (Fin m)) (o y : Fin n) :
    p.P.pr (fun a => ¬ p.stable B T U o y a) ≤ (T+1:ℝ)*failure p.z := by
  let α := fraction n U
  let u := guard p.c p.z B α
  have nu : 0 ≤ u := add_nonneg (fraction_nn ..) (deviation_nn w.pos.le w.rank)
  have su : u ≤ 2 := guard_small w U
  let E (t : ℕ) := p.loadFail 0 t o (fun _ => fun j : ↥U => j.val)
    (fun _ _ => y) B u
  have tail (t : ℕ) (ht : t ∈ range (T+1)) : p.P.pr (E t) ≤ failure p.z :=
    vertical (w.shorten (Nat.le_of_lt_succ (mem_range.mp ht))) o _ Subtype.val_injective y nu su
  have main (a) (no : ∀ t ∈ range (T+1), ¬ E t a) : p.stable B T U o y a := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro le hist
      have cap : p.loadGood 0 t o (fun _ => fun j : ↥U => j.val)
          (fun _ _ => y) u a :=
        ⟨hist,fun i hi _ => amount_le
          (ih i.val hi (hi.le.trans le) (p.restrict hist hi.le))⟩
      by_contra! high
      apply no t (mem_range.mpr (Nat.lt_succ_of_le le))
      refine ⟨cap,?_⟩
      change error p.z p.c B u 1 ≤ |p.amount U o y a t - p.amount U o y a 0|
      rw [amount_zero]
      exact (guard_bound w.pos.le w.coefficient w.rank (fraction_nn ..) su w.large).trans high.le
  refine ((p.P.union_bound (range (T+1)) E ?_).trans (sum_le_sum tail)).trans_eq (by simp)
  intro a bad
  by_contra! no
  exact bad (main a no)

end Run
end RotaPacking.Main
