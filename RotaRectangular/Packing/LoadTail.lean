module

public import RotaRectangular.Packing.Run

/-! Scalar deviations before the first failed check. The selected entries
may be determined by the history through the start of the interval. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Seq

namespace RotaPacking.Main.Run

variable {n m s T : ℕ} {X : Type} [Fintype X] {a : Log n m}
  {p : Run n m} {u B : ℝ} {o : Fin n}
  {f : Log n m → X → Fin m} {g : Log n m → X → Fin n}

def loadAt (p : Run n m) (o : Fin n) (f : Log n m → X → Fin m)
    (g : Log n m → X → Fin n) (a : Log n m) (t : ℕ) :=
  load (p.board a t) o (f a) (g a)

def loadGood (p : Run n m) (s T : ℕ) (o : Fin n) (f : Log n m → X → Fin m)
    (g : Log n m → X → Fin n) (u : ℝ) (a : Log n m) :=
  p.history T a ∧ ∀ i : Fin n, i.val < T → s ≤ i.val → p.loadAt o f g a i.val ≤ u

def loadFail (p : Run n m) (s T : ℕ) (o : Fin n) (f : Log n m → X → Fin m)
    (g : Log n m → X → Fin n) (B u : ℝ) (a : Log n m) :=
  p.loadGood s T o f g u a ∧
  error p.z p.c B u 1 ≤ |p.loadAt o f g a T - p.loadAt o f g a s|

theorem load_tail (w : p.Budget T B) (st : s ≤ T) (nu : 0 ≤ u)
    (ff : Frozen s f) (fg : Frozen s g)
    (test : ∀ i : Fin n, i.val < T → s ≤ i.val → ∀ a, p.check i a →
      p.loadAt o f g a i.val ≤ u → ∃ G : Frame n m → Prop,
      (p.K i.val a).pr (fun x => ¬ G x) ≤ exceptional p.z ∧
      Scalar (p.K i.val a)
        (change (p.K i.val a) p.ρ (p.board a i.val) i o G (f a) (g a))
        (meanStep p.b p.z p.c u i.val) (varStep p.b u i.val) (stepSize B 1)) :
    p.P.pr (p.loadFail s T o f g B u) ≤ failure p.z := by
  classical
  choose! G rare localBd using test
  let D : Acts n (Frame n m) ℝ := fun i a =>
    change (p.K i.val a) p.ρ (p.board a i.val) i o (G i a) (f a) (g a)
  let H : Check n (Frame n m) := fun i a => p.check i a ∧ p.loadAt o f g a i.val ≤ u
  have track : Track p.K s T (p.loadGood s T o f g u) (p.loadAt o f g) H G D
      (exceptional p.z) := by
    refine ⟨st,w.end_time,(Real.exp_pos _).le,
      fun i hi low a h => rare i hi low a h.1 h.2,?_,?_⟩
    · intro a _ good i hi low
      refine ⟨good.1 i hi,?_⟩
      simpa [loadAt,ff a _ low,fg a _ low] using good.2 i hi low
    · intro a ha _ i hi low ok
      unfold D loadAt
      rw [change_eq (p.support ha i) ok,ff a _ low,fg a _ low,p.board_take,p.board_step]
  have bound := track.scalar (meanStep p.b p.z p.c u) (varStep p.b u)
    (variance_nn w.rank nu) (stepSize_pos w.rank (show (0:ℝ) < 1 by norm_num))
    (show 0 < 50*p.z by linarith [w.pos]) (w.mean_nn nu) (Window.var_nn nu)
    (fun i hi low a h => localBd i hi low a h.1 h.2) (w.varSum nu)
  have mul : (2:ℝ) ≤ 2 * Real.exp p.z :=
    le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr w.pos.le)
  refine le_trans (p.P.pr_mono ?_) (bound.trans (w.total mul))
  exact fun _ e => ⟨e.1,(w.threshold nu 1).trans e.2⟩

theorem numeric (w : p.Budget T B) (nu : 0 ≤ u) {i : Fin n} (hi : i.val < T) :
    (4/p.b i.val)^2*Burden.constant 60*u ≤ varStep p.b u i.val ∧
      4/p.b i.val ≤ stepSize B 1 := by
  constructor
  · unfold varStep secondCost
    linarith [mul_nonneg (sq_nonneg (4/p.b i.val)) nu]
  · unfold stepSize
    rw [mul_one]
    exact (div_le_div_of_nonneg_left (by norm_num) w.rank (w.lower _ hi)).trans
      (div_le_div_of_nonneg_right (by norm_num) w.rank.le)

theorem vertical (w : p.Budget T B) (o : Fin n) (f : X → Fin m)
    (inj : Function.Injective f) (y : Fin n) (nu : 0 ≤ u) (su : u ≤ 2) :
    p.P.pr (p.loadFail 0 T o (fun _ => f) (fun _ _ => y) B u) ≤ failure p.z := by
  apply load_tail w (Nat.zero_le _) nu (fixed _ _) (fixed _ _)
  intro i hi _ a r small
  let Z := deleted p.A p.ρ (p.board a i.val) i o f y
  let G (x) := (Z x).card ≤ cutOrder p.z
  have h := Field.column r o inj y (w.depth.trans (Nat.le_succ _))
  have bad : (p.K i.val a).pr (fun x => ¬ G x) ≤ exceptional p.z := by
    have le := Field.load_size r (D:=candidates (p.board a i.val) o f y)
      (g:=fun _ => y) (fun _ hx => (mem_filter.mp hx).2)
    have e := (Cutoff.ordinary w.log su).tail h
      (le.trans (mul_le_mul_of_nonneg_left small (by norm_num)))
    exact e.trans (Real.exp_le_exp.mpr (by linarith [w.log]))
  exact ⟨G,bad,Field.scalar r h (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ => deleted_iff _) bad (fun _ => id) small su (w.first nu hi)
    (numeric w nu hi).1 (numeric w nu hi).2⟩

theorem horizontal (w : p.Budget T B) (st : s ≤ T) (o : Fin n) (j : Fin m)
    (fg : Frozen s g) (inj : ∀ a, Function.Injective (g a)) (nu : 0 ≤ u) (su : u ≤ 2) :
    p.P.pr (p.loadFail s T o (fun _ _ => j) g B u) ≤ failure p.z := by
  apply load_tail w st nu (fixed _ _) fg
  intro i hi _ a r small
  have h := Field.row r o j (g a)
  have bad : (p.K i.val a).pr (fun _ => ¬ True) ≤ exceptional p.z := by
    simpa [Law.pr,exceptional] using (Real.exp_pos (-80*p.z)).le
  exact ⟨fun _ => True,bad,Field.scalar r h (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ => removed_iff _) bad (fun x _ => Field.one_loss r o j (inj a) x) small su
    (w.first nu hi) (numeric w nu hi).1 (numeric w nu hi).2⟩

end RotaPacking.Main.Run
