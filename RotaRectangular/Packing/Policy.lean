module

public import RotaRectangular.Packing.FullControl

/-! A concrete row policy, defined on every prefix. When the deterministic
checks pass, its law is precisely the matching law, including the
coin-test failure branch. -/

@[expose] public section
noncomputable section
open Finset RotaRectangular RotaPacking.Walk RotaPacking.Seq

namespace RotaPacking.Main

def switchCap : ℝ := 20000000

def coinGap (n : ℕ) {m : ℕ} (U : Finset (Fin m)) (q : ℝ) := q - fraction n U

def accuracy (z b : ℝ) :=
  totalError 1 (10/b/2) (exceptional z) (2 * edgeError switchCap z b)

variable {n m T : ℕ} {A : Pattern n m} {ρ : Ranks n m} {i : Fin n}
  {S : Board n m} {b z c q : ℝ} {l : ℕ}

def liveRows (S : Board n m) (A : Pattern n m) (i : Fin n) :=
  fun j : ↥(A i) => (S j.val).live i

def Rule (S : Board n m) (A : Pattern n m) (i : Fin n) (q b z : ℝ) (l : ℕ) :=
  Ready (liveRows S A i) (Pass (liveRows S A i) q (coinGap n (A i) q))
    (10/b) (gap switchCap z b) l (switchDepth z)

def policy (S : Board n m) (A : Pattern n m) (i : Fin n) (P : Law (Finset (Fin n)))
    (q b z : ℝ) (l : ℕ) : Law (Frame n m) := by
  classical
  exact if r : Rule S A i q b z l then draw (D:=A i) (L:=fun j => (S j).live i) r P else Law.point default

theorem policy_eq (r : Rule S A i q b z l) (P : Law (Finset (Fin n))) :
    policy S A i P q b z l = draw (D:=A i) (L:=fun j => (S j).live i) r P := by
  classical
  rw [policy,dite_eq_left r]

def make (A : Pattern n m) (ρ : Ranks n m) (b : ℕ → ℝ)
    (q : Fin n → ℝ) (P : Fin n → Law (Finset (Fin n))) (z c : ℝ) (l : ℕ) : Run n m where
  A := A
  ρ := ρ
  K := fun t a => if h : t < n then
    policy (state ρ a t) A ⟨t,h⟩ (P ⟨t,h⟩) (q ⟨t,h⟩) (b t) z l else Law.point default
  b := b
  ε := fun t => accuracy z (b t)
  z := z
  c := c
  l := l

def toleranceSq (c z b : ℝ) := (tolerance c * Real.sqrt (z/b))^2

structure Room (n : ℕ) (m : ℕ) (b z c k : ℝ) (l : ℕ) : Prop where
  scale : 4 ≤ b
  limit : b ≤ n
  slack : 0 < k
  order : (l:ℝ) ≤ switchCap*z
  error : edgeError switchCap z b ≤ 1
  load : 32*deviation c z b 1 ≤ k
  coins : 10000000*z ≤ k^2*b

namespace Run

variable {p : Run n m} {a : Log n m}

def control (p : Run n m) (i : Fin n) (a : Log n m) :=
  p.operator (p.b i.val) i.val i a ∧
    ∀ y, |p.amount (p.A i) i y a i.val - fraction n (p.A i)| ≤
      deviation p.c p.z (p.b i.val) (fraction n (p.A i))

theorem control_tail (w : p.RegularTime i.val (p.b i.val)) :
    p.P.pr (fun a => p.history i.val a ∧ ¬ p.control i a) ≤
      2*(n*((i.val+1:ℝ)*failure p.z)) + failure p.z := by
  let E (y : Fin n) (a) := ¬ p.stable (p.b i.val) i.val (p.A i) i y a
  have loads : p.P.pr (fun a => ∃ y, E y a) ≤ n*((i.val+1:ℝ)*failure p.z) := by
    refine ((p.P.union_bound univ E (fun _ h =>
      by obtain ⟨y,hy⟩ := h; exact ⟨y,mem_univ _,hy⟩)).trans
      (sum_le_sum (fun y _ => stable_tail w (p.A i) i y))).trans_eq (by simp)
  refine ((p.P.union_two ?_).trans (add_le_add (operator_tail w i) loads)).trans_eq (by ring)
  rintro a ⟨h,bad⟩
  by_contra! no
  exact bad ⟨no.1 h,fun y => of_not_not (no.2 y) _ le_rfl h⟩

theorem balanced (w : p.RegularTime i.val (p.b i.val))
    (room : Room n m (p.b i.val) p.z p.c (coinGap n (p.A i) q) p.l)
    (low : 3/4 ≤ q) (up : q ≤ 1)
    (valid : ∀ j, Column.Valid (p.ρ j) (p.board a i.val j) (degree p.A i.val j))
    (ranks : ∀ j, p.b i.val/2 ≤ degree p.A i.val j)
    (h : p.control i a) :
    Balanced (liveRows (p.board a i.val) p.A i) q (coinGap n (p.A i) q)
      (10/p.b i.val) (toleranceSq p.c p.z (p.b i.val)) := by
  have bp := w.rank
  have np : 0 < (n:ℝ) := bp.trans_le room.limit
  have size (x : ↥(p.A i)) :
      p.b i.val/2 ≤ ((liveRows (p.board a i.val) p.A i x).card:ℝ) := by
    simp only [liveRows,(valid _).size]
    exact ranks _
  have pos (x : ↥(p.A i)) := (show 0 < p.b i.val/2 by positivity).trans_le (size x)
  refine ⟨low,up,room.slack,by rw [Fintype.card_fin]; exact_mod_cast np,
    by simp [coinGap,fraction],?_,?_,?_,?_,?_,sq_nonneg _,?_⟩
  · rw [Fintype.card_fin]
    exact (div_le_div_of_nonneg_left (by norm_num) bp room.limit).trans
      (div_le_div_of_nonneg_right (by norm_num) bp.le)
  · intro x; exact card_pos.mp (by exact_mod_cast pos x)
  · intro x
    rw [inv_eq_one_div,show 10/p.b i.val/2 = 5/p.b i.val by ring,
      div_le_div_iff₀ (pos x) bp]
    linarith [size x]
  · intro y
    rw [Fintype.card_fin,Fintype.card_coe]
    have eq := (h.2 y).trans (deviation_le w.pos.le bp (fraction_le w.width (p.A i)))
    exact eq.trans (by linarith [room.load,deviation_nn (c:=p.c) (α:=1) w.pos.le bp])
  · rw [Fintype.card_fin]
    exact Norm.rows h.1 (f:=fun x : ↥(p.A i) => x.val) Subtype.val_injective
  · have tn := tol_large w.coefficient
    have ex : tolerance p.c * Real.sqrt (p.z/p.b i.val) ≤
        deviation p.c p.z (p.b i.val) 1 := by
      unfold deviation
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg w.pos.le bp.le))
        (by linarith)
    have nn : 0 ≤ tolerance p.c * Real.sqrt (p.z/p.b i.val) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have small := ex.trans w.small
    unfold toleranceSq
    nlinarith [room.load]

end Run
end RotaPacking.Main
