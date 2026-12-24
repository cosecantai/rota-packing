module

public import RotaRectangular.Packing.CellLaw
public import RotaRectangular.Packing.LeftLoss

/-! Replay estimates at a valid unmarked row. A prescribed dummy
partner costs at most eighteen times the free fraction. A proposal
prefix incurs one more inverse-floor factor. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local RotaPacking.Walk
open RotaPacking.Seq RotaRectangular.TraceBound

namespace RotaPacking.Late

variable {n m t l H k : ℕ} {D J : Finset (Fin m)} {G : Finset (Fin n) → Prop}
  {L : Fin m → Finset (Fin n)} {B η u c : ℝ} {P : Law (Finset (Fin n))}

theorem unmarked_loss (inc : J ⊆ D)
    (r : Main.Ready (fun j : ↥D => L j) G B η l H)
    (ok : G univ) (marks : Marks P id (fun _ => 1) univ)
    (order : D.card < n) (size : J.card+t ≤ l+1)
    (load : ∀ y, 1-∑ j : ↥D, weights (fun j : ↥D => L j) j y ≤ u)
    (nn : 0 ≤ u) (cp : 0 < c) (a : Frame n m) (S : Finset (Fin n)) :
    (Replay.rest (Main.draw r P) (see J) (pass J) a).pr
      (fun x => c + t ≤ hits S (free x)) ≤ (S.card * (9*u) / c)^t := by
  let d := padding ↥D (univ : Finset (Fin n))
  have dp : 0 < d := by simpa [padding,d] using Nat.sub_pos_of_lt order
  have reg := r.regular univ ok
  let Q := matching reg.toStochastic
  have eq : Main.draw (D:=D) (L:=L) r P = Q.map (outcome D) := by
    apply Law.extensional
    intro x
    rw [← Law.pr_singleton,unmarked r ok marks]
    exact (Q.mass_map _ _).symm
  rw [eq]
  obtain ⟨M,_⟩ := reg.toStochastic.positive
  obtain ⟨F,τ,le,sep,pos,id⟩ := replay_matching inc Q M a
  rw [id,Law.pr_map]
  have mass (y) (_ : y ∈ S.map (allIn (Fin n))) :
      ∑ x ∈ dummy ↥D d, full (fun j : ↥D => L j) univ d x y ≤ u :=
    (dummy_mass D L y.val dp).trans_le (load y.val)
  have tail := removed_tail reg (r.band univ ok) (by omega : F.card+t ≤ l+1) sep pos mass nn cp
  rw [card_map] at tail
  simp_rw [← count_free]
  exact tail

variable {p : Run n m} {d : Scheme n} {a b : Log n m}
  {P' : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {T : Finset (Fin m)}
  {i : Fin n} {β : ℝ}

structure CellScale (p : Run n m) (q : Fin n → ℝ) (d : Scheme n) (k : ℕ) (β : ℝ)
    (i : Fin n) : Prop where
  late : LateStep p q i
  short : (d.h i : ℝ) * ((switchDepth p.z : ℝ)+2) ≤ d.w i
  size : k + d.h i ≤ p.l
  rate : 9 * (2 * Main.slack p.A i) / d.w i ≤ β

theorem replay_at (p : Run n m) (T : Finset (Fin m)) (a b : Log n m) (i : Fin n) :
    Replay.replay (Local.replay p T) a i.val b = Replay.rest (p.K i.val b)
      (see (focus p.A T i)) (pass (focus p.A T i)) (a i) := by
  simp [Replay.replay,Local.replay,Seq.get]

variable (w : Calibrated p q P')
include w

theorem slack_upper (s : LateStep p q i) (earlier : p.Earlier i b) (y : Fin n) :
    1-∑ j : ↥(p.A i), weights (liveRows (p.board b i.val) p.A i) j y ≤ 2*Main.slack p.A i := by
  have t := w.current i
  have le := (earlier.2.2 y).trans
    ((deviation_le t.pos.le t.rank (fraction_le t.width (p.A i))).trans s.load)
  have e : |(1-∑ j : ↥(p.A i), weights (liveRows (p.board b i.val) p.A i) j y) -
      Main.slack p.A i| ≤ precision * Main.slack p.A i := by
    unfold Main.slack
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact le
  linarith only [(abs_le.mp e).2,mul_le_mul_of_nonneg_right precision_small s.initial.slack.le,
    s.initial.slack]

set_option maxHeartbeats 500000 in
theorem valid_cell (s : CellScale p q d k β i) (short : T.card ≤ k)
    (earlier : p.Earlier i b) (a : Log n m) (S : Finset (Fin n)) :
    Cap (cell (d.pos i) (d.h i) (Replay.replay (Local.replay p T) a i.val b) S) β := by
  have ready := w.ready earlier.1 earlier.2
  have bal := w.balanced earlier.1 earlier.2
  have marks := w.marks i
  rw [s.late.late] at marks
  rw [replay_at,w.kernel,policy_eq ready]
  have num := (card_le_card (subset_selected p.A T i)).trans short
  refine unmarked_cell (L:=fun j => (p.board b i.val j).live i) (d.pos i) (subset_active p.A T i) ready (bal.pass_all s.late.late)
    marks s.late.room s.short ((Nat.add_le_add_right num _).trans s.size) ?_ _ _
  intro y
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (slack_upper w s.late earlier y) (by norm_num)) (d.pos i).le) s.rate

set_option maxHeartbeats 500000 in
theorem valid_loss (s : LateStep p q i) (size : T.card+t ≤ p.l+1)
    (earlier : p.Earlier i b) (cp : 0 < c) (a : Log n m) (S : Finset (Fin n)) :
    (Replay.replay (Local.replay p T) a i.val b).pr (fun x => c+t ≤ hits S (free x)) ≤
      (S.card * (9*(2*Main.slack p.A i)) / c)^t := by
  have ready := w.ready earlier.1 earlier.2
  have bal := w.balanced earlier.1 earlier.2
  have marks := w.marks i
  rw [s.late] at marks
  rw [replay_at,w.kernel,policy_eq ready]
  have num := card_le_card (subset_selected p.A T i)
  exact unmarked_loss (L:=fun j => (p.board b i.val j).live i) (subset_active p.A T i) ready (bal.pass_all s.late)
    marks s.room ((Nat.add_le_add_right num _).trans size) (slack_upper w s earlier)
    (mul_nonneg (by norm_num) s.initial.slack.le) cp _ _

end RotaPacking.Late
