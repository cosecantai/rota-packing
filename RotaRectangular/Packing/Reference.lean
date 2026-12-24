module

public import RotaRectangular.Packing.LocalRow

/-! The local path generator and the conditional replay used in P12.
Prefixes are compared only when the global deterministic checks pass
and both states agree in the selected columns. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.LocalDraw
open RotaPacking.Walk (edgeError)

namespace RotaPacking.Main.Local

variable {n m k : ℕ} {p : Run n m} {a b : Log n m} {i : Fin n} {T : Finset (Fin m)}
  {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}

def lists (p : Run n m) (T : Finset (Fin m)) (i : Fin n) (a : Log n m) :=
  liveRows (p.board a i.val) (focus p.A T) i

def refKernel (p : Run n m) (P : Fin n → Law (Finset (Fin n))) (T : Finset (Fin m)) :
    Kernel n (Frame n m) := fun t a =>
  if h : t < n then localRow (lists p T ⟨t,h⟩ a) (P ⟨t,h⟩) else Law.point default

def rangeAt (A : Pattern n m) (T : Finset (Fin m)) (t : ℕ) :=
  if h : t < n then focus A T ⟨t,h⟩ else ∅

def π (A : Pattern n m) (T : Finset (Fin m)) (t : ℕ) (_ _ : Log n m) :=
  see (n:=n) (rangeAt A T t)

def tests (A : Pattern n m) (T : Finset (Fin m)) (t : ℕ) (_ _ : Log n m) :=
  pass (n:=n) (rangeAt A T t)

def go (p : Run n m) (T : Finset (Fin m)) (t : ℕ) (a b : Log n m) :=
  ∃ h : t < n, p.Earlier ⟨t,h⟩ b ∧ ∀ j ∈ T, p.board a t j = p.board b t j

def replay (p : Run n m) (T : Finset (Fin m)) :
    Replay.Rest n (Frame n m) (Frame n m) :=
  fun t _ b => Replay.rest (p.K t b) (see (rangeAt p.A T t)) (pass (rangeAt p.A T t))

def factor (p : Run n m) (P : Fin n → Law (Finset (Fin n))) (T : Finset (Fin m)) :=
  Replay.byStep p.K (refKernel p P T) (go p T) (π p.A T) (tests p.A T)

def joint (p : Run n m) (P : Fin n → Law (Finset (Fin n))) (T : Finset (Fin m)) :=
  Replay.joint (refKernel p P T) (replay p T)

@[simp] theorem ref_at (p : Run n m) (P : Fin n → Law (Finset (Fin n)))
    (T : Finset (Fin m)) (i : Fin n) (a : Log n m) :
    refKernel p P T i.val a = localRow (lists p T i a) (P i) := by simp [refKernel]

@[simp] theorem range_at (A : Pattern n m) (T : Finset (Fin m)) (i : Fin n) :
    rangeAt A T i.val = focus A T i := by simp [rangeAt]

theorem subset_active (A : Pattern n m) (T : Finset (Fin m)) (i : Fin n) :
    focus A T i ⊆ A i := inter_subset_left

theorem subset_selected (A : Pattern n m) (T : Finset (Fin m)) (i : Fin n) :
    focus A T i ⊆ T := inter_subset_right

def invCap (b : ℝ) := 10/b/2
def localError (z b : ℝ) (d : ℕ) :=
  totalError d (invCap b) (exceptional z) (2*d*edgeError switchCap z b)

structure Scale (p : Run n m) (q : Fin n → ℝ) (k : ℕ) (δ : ℕ → ℝ) : Prop where
  size : k ≤ p.l+1
  square : ∀ i : Fin n, (k:ℝ)^2 ≤ p.b i.val/2
  cheap : ∀ i : Fin n, (k:ℝ)^2 * invCap (p.b i.val) ≤ 1/2
  common : ∀ i, ∀ d ≤ k, 1/2 ≤ q i ^ d
  gap : ∀ i : Fin n, (k:ℝ)*coinGap n (p.A i) (q i) ≤ 1
  edge : ∀ i : Fin n, (k:ℝ)*edgeError switchCap p.z (p.b i.val) ≤ 1
  cost : ∀ i : Fin n, ∀ d ≤ k, localError p.z (p.b i.val) d + (d:ℝ)^2*invCap (p.b i.val) ≤ δ i.val
  nonneg : ∀ t < n, 0 ≤ δ t
  big : 12 ≤ p.z^3
  tiny : ∀ t < n, p.z^3 * δ t ≤ 1
  budget : (p.z^3)^2 * (∑ t ∈ range n, (δ t)^2) ≤ p.z^3/20

theorem cap_nn (w : Calibrated p q P) (i : Fin n) : 0 ≤ invCap (p.b i.val) := by
  have := (w.current i).rank
  unfold invCap
  positivity

theorem err_nn (w : Calibrated p q P) (i : Fin n) (d : ℕ) :
    0 ≤ localError p.z (p.b i.val) d := by
  have := (w.current i).rank
  unfold localError totalError coinError Reciprocal.meanCost exceptional invCap edgeError Walk.gap switchCap
  positivity

theorem Scale.collisions (s : Scale p q k δ) (w : Calibrated p q P)
    (short : T.card ≤ k) (i : Fin n) :
    Law.collisionCost ↥(focus p.A T i) (invCap (p.b i.val)) ≤ 1/2 := by
  have le := (card_le_card (subset_selected p.A T i)).trans short
  rw [Law.collisionCost,Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr le) 2) (cap_nn w i)).trans (s.cheap i)

theorem aligned (h : go p T i.val a b) :
    p.Earlier i b ∧ lists p T i a = lists p T i b := by
  obtain ⟨_,ok,eq⟩ := h
  refine ⟨ok,?_⟩
  funext j
  rw [lists,lists,liveRows,liveRows,eq _ (subset_selected _ _ _ j.property)]

theorem compatible (h : p.Success b) (T : Finset (Fin m)) (i : Fin n) :
    go p T i.val (Seq.take i.val (project p.A T b)) (Seq.take i.val b) :=
  ⟨i.isLt,h.prefix i,fun _ hj => prefix_projected (h.before _ i.isLt.le) hj⟩

end RotaPacking.Main.Local
