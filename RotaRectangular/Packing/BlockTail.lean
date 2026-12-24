module

public import RotaRectangular.Packing.LoadTail

/-! P8 for a matrix restriction at an arbitrary endpoint. The selected
token set can be random and is fixed at the beginning of the interval. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound RotaPacking.Seq

namespace RotaPacking.Main.Run

variable {n m s T k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
  {p : Run n m} {u B : ℝ} {o : Fin n}
  {f : X → Fin m} {g : Log n m → Y → Fin n}

def view (p : Run n m) (o : Fin n) (f : X → Fin m)
    (g : Log n m → Y → Fin n) (a : Log n m) (t : ℕ) :=
  (value (p.board a t) o).submatrix f (g a)

def bounded (p : Run n m) (o : Fin n) (f : X → Fin m)
    (g : Log n m → Y → Fin n) (u : ℝ) (a : Log n m) (t : ℕ) :=
  (∀ x, ∑ y, value (p.board a t) o (f x) (g a y) ≤ u) ∧
  (∀ y, ∑ x, value (p.board a t) o (f x) (g a y) ≤ u)

def viewGood (p : Run n m) (s T : ℕ) (o : Fin n) (f : X → Fin m)
    (g : Log n m → Y → Fin n) (u : ℝ) (a : Log n m) :=
  p.history T a ∧ ∀ i : Fin n, i.val < T → s ≤ i.val → p.bounded o f g u a i.val

def viewFail (p : Run n m) (s T : ℕ) (o : Fin n) (f : X → Fin m)
    (g : Log n m → Y → Fin n) (B u : ℝ) (k : ℕ) (a : Log n m) :=
  p.viewGood s T o f g u a ∧
    ¬ controls (p.view o f g a T - p.view o f g a s)
      ((error p.z p.c B u (Real.sqrt (2+k)))^2)

theorem view_tail (w : p.Budget T B) (st : s ≤ T) (nu : 0 ≤ u) (su : u ≤ 2)
    (cut : Cutoff p.z u k) (sz : (m:ℝ) ≤ Real.exp p.z) (o : Fin n)
    (ij : Function.Injective f) (fg : Frozen s g) (ig : ∀ a, Function.Injective (g a)) :
    p.P.pr (p.viewFail s T o f g B u k) ≤ failure p.z := by
  classical
  have cx : (Fintype.card X:ℝ) ≤ Real.exp p.z := by
    have card := Fintype.card_le_of_injective f ij
    rw [Fintype.card_fin] at card
    exact (Nat.cast_le.mpr card).trans sz
  have cy : (Fintype.card Y:ℝ) ≤ Real.exp p.z := by
    have card := Fintype.card_le_of_injective _ (ig default)
    rw [Fintype.card_fin] at card
    exact (Nat.cast_le.mpr card).trans w.order
  let G : Acts n (Frame n m) Prop := fun i a =>
    within p.A p.ρ (p.board a i.val) i o f (g a) k
  let D : Acts n (Frame n m) (Matrix X Y ℝ) := fun i a =>
    block (p.K i.val a) p.ρ (p.board a i.val) i o (G i a) f (g a)
  let H : Check n (Frame n m) := fun i a => p.check i a ∧ p.bounded o f g u a i.val
  have rare (i : Fin n) (a) (h : H i a) : (p.K i.val a).pr (fun x => ¬ G i a x) ≤
      exceptional p.z := Field.safe h.1 w.log w.depth cut ij cy h.2.2
  have track : Track p.K s T (p.viewGood s T o f g u) (p.view o f g) H G D
      (exceptional p.z) := by
    refine ⟨st,w.end_time,(Real.exp_pos _).le,fun i _ _ a h => rare i a h,?_,?_⟩
    · intro a _ good i hi low
      refine ⟨good.1 i hi,?_⟩
      simpa [bounded,fg a _ low] using good.2 i hi low
    · intro a ha _ i _ low ok
      have yes := p.support ha i
      ext x y
      simp only [D,block,clip,bit_yes (And.intro yes ok),one_smul,delta,
        view,p.board_take,p.board_step,fg a _ low,submatrix_apply,Matrix.sub_apply]
  let J := Real.sqrt (2+(k:ℝ))
  have jp : 0 < J := by unfold J; positivity
  have step (i : Fin n) (hi : i.val < T) (_ : s ≤ i.val) (a) (h : H i a) :
      Rect (p.K i.val a) (D i a)
        (meanStep p.b p.z p.c u i.val) (varStep p.b u i.val) (stepSize B J) := by
    have depth : 1 ≤ p.l := by
      have le := w.depth
      unfold cutOrder at le
      omega
    refine Field.block_rect h.1 (rare i a h) (fun _ good => good) ij (ig a)
      nu su h.2.1 h.2.2 depth (w.tiny _ hi) (w.first nu hi) ?_ ?_
    · unfold varStep secondCost
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Burden.constant_pos (by norm_num : (0:ℝ) ≤ 60)).le) nu
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) w.rank (w.lower _ hi)) jp.le
  have tail := track.matrix (meanStep p.b p.z p.c u) (varStep p.b u)
    (variance_nn w.rank nu) (stepSize_pos w.rank jp)
    (show 0 < 50*p.z by linarith [w.pos]) (w.mean_nn nu) (Window.var_nn nu) step (w.varSum nu)
  refine le_trans (p.P.pr_mono ?_) (tail.trans (w.total (by linarith)))
  intro a h
  refine ⟨h.1,fun e => h.2 (Norm.grow e (pow_le_pow_left₀ ?_ (w.threshold nu J) 2))⟩
  have stepPos := stepSize_pos w.rank jp
  have zPos := w.pos
  exact add_nonneg (sum_nonneg fun t ht => w.mean_nn nu t (mem_range.mp ht))
    (radius_pos stepPos (by positivity)).le

end RotaPacking.Main.Run
