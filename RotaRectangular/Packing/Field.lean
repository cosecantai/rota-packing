module

public import RotaRectangular.Packing.Rate
public import RotaRectangular.Packing.Clipped

/-! One step tracked simultaneously on every live list. There is a
single triggering token per target edge in an active cell, chosen before
the draw. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Column

namespace RotaPacking.Main

abbrev Board (n m : ℕ) := Fin m → Column n

variable {n m l : ℕ} {A : Pattern n m} {ρ : Ranks n m} {S : Board n m}
  {d : Fin m → ℕ} {i o : Fin n} {b δ ε : ℝ}
  {Q : Law (Frame n m)} {a : Frame n m} {j : Fin m} {y : Fin n}

def next (ρ : Ranks n m) (S : Board n m) (i : Fin n) (a : Frame n m) : Board n m :=
  fun j => move (ρ j) (S j) ((a.2.2 j).map (fun x => (i,x)))

def value (S : Board n m) (o : Fin n) := weights (fun j => (S j).live o)

def trigger (A : Pattern n m) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (a : Frame n m) (j : Fin m) (y : Fin n) :=
  j ∈ A i ∧ y ∈ (S j).live o ∧ a.2.2 j = some (source (ρ j) (S j) i o y)

def delta (ρ : Ranks n m) (S : Board n m) (i o : Fin n) (a : Frame n m) :=
  value (next ρ S i a) o - value S o

theorem value_nn (S : Board n m) (o : Fin n) (j : Fin m) (y : Fin n) :
    0 ≤ value S o j y := mul_nonneg (bit_nn _) (by positivity)

structure Field (A : Pattern n m) (ρ : Ranks n m) (S : Board n m) (d : Fin m → ℕ)
    (i : Fin n) (Q : Law (Frame n m)) (b δ ε : ℝ) (l : ℕ) : Prop where
  valid : ∀ j, Valid (ρ j) (S j) (d j)
  ranks : ∀ j, b/2 ≤ d j ∧ (d j:ℝ) ≤ 3*b
  rate : Rate A (fun j => (S j).live i) i Q b δ ε l

namespace Field

variable (r : Field A ρ S d i Q b δ ε l)
include r

theorem pos : 0 < b := by linarith [r.rate.scale]

theorem two (j : Fin m) : 2 ≤ d j := by
  exact_mod_cast (show (2:ℝ) ≤ d j by linarith [(r.ranks j).1,r.rate.scale])

theorem live_value (hy : y ∈ (S j).live o) :
    value S o j y = (d j:ℝ)⁻¹ := by
  simp [value,weights,hy,(r.valid j).size]

theorem live_lower (hy : y ∈ (S j).live o) :
    1 ≤ 3*b * value S o j y := by
  rw [r.live_value hy,← div_eq_mul_inv,le_div_iff₀ (by
    have h := r.two j; positivity),one_mul]
  exact (r.ranks j).2

theorem live_upper (o : Fin n) (j : Fin m) (y : Fin n) :
    value S o j y ≤ 1 := by
  by_cases hy : y ∈ (S j).live o
  · rw [r.live_value hy]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) (r.two j)))
  · simp [value,weights,hy]

theorem scale (j : Fin m) : 0 < ((d j:ℝ)-1)⁻¹ ∧ ((d j:ℝ)-1)⁻¹ ≤ 4/b := by
  have p : 0 < (d j:ℝ)-1 := by
    have g : (2:ℝ) ≤ d j := by exact_mod_cast r.two j
    linarith
  refine ⟨inv_pos.mpr p,?_⟩
  rw [inv_eq_one_div,div_le_div_iff₀ p r.pos]
  linarith [(r.ranks j).1,r.rate.scale]

theorem raw (ha : Q.w a ≠ 0) (o : Fin n) (j : Fin m) (y : Fin n) :
    delta ρ S i o a j y =
      (bit (j ∈ A i) * ((d j:ℝ)-1)⁻¹) *
      (bit (a.2.1 = true) * value S o j y - bit (trigger A ρ S i o a j y)) := by
  have zero (no : a.2.2 j = none) :
      delta ρ S i o a j y = 0 := by simp [delta,value,weights,next,no,move]
  rcases r.rate.support a ha with ⟨fail,no⟩|yes
  · simp [zero (no j),fail,trigger,no j]
  by_cases active : j ∈ A i
  · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((yes.full j).mpr active)
    have mem := (mem_inter.mp (yes.source j x hx)).1
    have h1 : 1 ≤ d j := (by decide : 1 ≤ 2).trans (r.two j)
    have rem : (next ρ S i a j) = play (ρ j) (S j) i x := by simp [next,hx,move]
    have size := ((r.valid j).update mem).size o
    have trigger_iff : trigger A ρ S i o a j y ↔ y ∈ (S j).live o ∧
        x = source (ρ j) (S j) i o y := by simp [trigger,active,hx]
    rw [delta,Matrix.sub_apply,bit_yes active,bit_yes yes.success,one_mul,one_mul]
    change bit (y ∈ (next ρ S i a j).live o) * (((next ρ S i a j).live o).card:ℝ)⁻¹ - _ = _
    rw [rem,size,Nat.cast_sub h1,Nat.cast_one,trigger_iff]
    by_cases hy : y ∈ (S j).live o
    · rw [(r.valid j).deletion mem hy,r.live_value hy]
      have p : 0 < (d j:ℝ)-1 := inv_pos.mp (r.scale j).1
      have dp : 0 < (d j:ℝ) := by linarith
      by_cases eq : x = source (ρ j) (S j) i o y
      · simp [eq,hy]
        field_simp
        ring
      · simp [eq,hy]
        field_simp
        ring
    · simp [value,weights,hy]
  · have no : a.2.2 j = none := by
      cases e : a.2.2 j with
      | none => rfl
      | some x => exact False.elim (active ((yes.full j).mp (by simp [e])))
    simp [zero no,active]

theorem unique (a : Frame n m) {z : Fin n} (hy : trigger A ρ S i o a j y)
    (hz : trigger A ρ S i o a j z) : y = z := by
  have eq := Option.some.inj (hy.2.2.symm.trans hz.2.2)
  have p := ((r.valid j).preimage i hy.2.1).2
  rw [eq] at p
  exact p.symm.trans ((r.valid j).preimage i hz.2.1).2

end Field
end RotaPacking.Main
