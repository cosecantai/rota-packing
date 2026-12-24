module

public import RotaRectangular.Packing.Frequency

/-! Assemble the rank and congestion conditions for the deterministic
early finishing argument. No proposal choices need to be fixed. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Main.Local RotaPacking.Column

namespace RotaPacking.Late

variable {n m c k₀ : ℕ} {p : Run n m} {a : Log n m} {I : Finset (Fin n)}
  {j l : Fin m} {h : Fin n → ℕ} {z : Book h m} {μ : ℝ} {cut : Fin m → ℕ}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ}

structure Funds (n k₀ c : ℕ) (μ z : ℝ) : Prop where
  nlarge : 2 ≤ n
  large : 10000000 * z ≤ μ
  money : 20000 * z ≤ k₀
  enough : 10 * (k₀:ℝ) ≤ μ
  payLists : 8 * (c:ℝ) * μ ≤ k₀ * (k₀:ℝ)
  paySets : 8 * c ≤ k₀

def smallPair (p : Run n m) (I : Finset (Fin n)) (a : Log n m) (j l : Fin m) :=
  (shared p (early p.A I j ∩ early p.A I l) {j,l} a).card ≤ 100

structure Safe (p : Run n m) (I : Finset (Fin n)) (k₀ c : ℕ) (cut : Fin m → ℕ)
    (μ : ℝ) (a : Log n m) (z : Book h m) : Prop where
  main : p.Success a
  column : ∀ j, Late.column p I j k₀ (cut j) μ a z
  pair : ∀ j l, j ≠ l → smallPair p I a j l
  freq : frequencyGood p I c a

variable (w : Calibrated p q P) (fund : Funds n k₀ c μ p.z)
include w fund

theorem counts (I : Finset (Fin n)) (j : Fin m) :
    Counts n (Fintype.card ↥(early p.A I j)) (ground p.A I j).card (degree p.A n j) p.z := by
  have t := w.horizon n le_rfl
  refine ⟨fund.nlarge,by linarith [t.log],t.order,?_,?_,Nat.sub_le ..⟩
  · simpa only [Fintype.card_coe,Fintype.card_fin] using card_le_univ (early p.A I j)
  · simpa [Token,Fintype.card_prod,pow_two] using card_le_univ (ground p.A I j)

theorem Safe.ready (safe : Safe p I k₀ c cut μ a z) :
    RotaPacking.Ready (stage p a).rank (bases p I a) (ground p.A I)
      ((stage p a).props z) (frameMarks a) (degree p.A n) cut μ (1/100) k₀ c := by
  have t := w.horizon n le_rfl
  have pos : 0 < (k₀:ℝ) := by linarith [t.log,fund.money]
  have size : (Fintype.card (Fin m):ℝ) ≤ Real.exp p.z := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr t.width).trans t.order
  refine ⟨fun j => live_early I (safe.main.played.valid w.rows j),
    fun j => (safe.main.played.valid w.rows j).top,fun j => (safe.column j).1,
    fun j => (safe.column j).2,by norm_num,by exact_mod_cast pos,
    fund.enough,fund.payLists,fund.paySets,?_,safe.freq,?_⟩
  · intro j l ne
    have small : ((shared p (early p.A I j ∩ early p.A I l) {j,l} a).card:ℝ) ≤ 100 := by
      exact_mod_cast (show _ ≤ 100 from safe.pair j l ne)
    change 1/100 * ((allTokens (markedBases p I a) j ∩ allTokens (markedBases p I a) l).card:ℝ)
      ≤ 1
    rw [shared_eq]
    linarith
  · exact total_guard_cost _ _ _ size (by linarith [t.log]) (counts w fund I)
      fund.large fund.money

end RotaPacking.Late
