module

public import RotaRectangular.Packing.LocalValid

/-! Inverse triggers for simultaneous survival of distinct tokens in
each active local column. The fixed target row is arbitrary. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.LocalDraw RotaPacking.Column

namespace RotaPacking.Main.Local

variable {n m k : ℕ} {p : Run n m} {a : Log n m} {i o : Fin n}
  {T : Finset (Fin m)} {q : Fin n → ℝ} {P : Fin n → Law (Finset (Fin n))} {δ : ℕ → ℝ}
  {Y : Fin m → Finset (Fin n)}

def kept (S : Board n m) (o : Fin n) (Y : Fin m → Finset (Fin n)) :=
  ∀ j, Y j ⊆ (S j).live o

def stay (p : Run n m) (o : Fin n) (Y : Fin m → Finset (Fin n))
    (i : Fin n) (a : Log n m) (x : Frame n m) :=
  kept (p.board a i.val) o Y ∧ kept (next p.ρ (p.board a i.val) i x) o Y

def forbid (p : Run n m) (T : Finset (Fin m)) (a : Log n m)
    (i o : Fin n) (Y : Fin m → Finset (Fin n)) (j : ↥(focus p.A T i)) :=
  (Y j.val).image (source (p.ρ j.val) (p.board a i.val j.val) i o)

def count (Y : Fin m → Finset (Fin n)) (j : Fin m) := (Y j).card

def survivalCost (p : Run n m) (k t : ℕ) := 4 * ((k:ℝ)^2 * invCap (p.b t))^2

theorem stays (p : Run n m) {a : Log n m} (h : kept (p.board a n) o Y) (i : Fin n) :
    stay p o Y i (Seq.take i.val a) (a i) := by
  have all (t : ℕ) (ht : t ≤ n) : kept (p.board a t) o Y :=
    fun j => (h j).trans (pool_mono p.ρ a o j ht)
  rw [stay,p.board_take,← p.board_step]
  exact ⟨all _ i.isLt.le,all _ i.isLt⟩

variable (w : Calibrated p q P)
include w

theorem blocked (played : Played p.ρ (focus p.A T) a i.val)
    (old : kept (p.board a i.val) o Y) (j : ↥(focus p.A T i)) :
    forbid p T a i o Y j ⊆ lists p T i a j ∧
    (forbid p T a i o Y j).card = count Y j.val ∧
    ∀ x ∈ lists p T i a j,
      Y j.val ⊆ (play (p.ρ j.val) (p.board a i.val j.val) i x).live o ↔
        x ∉ forbid p T a i o Y j :=
  (played.valid w.rows j.val).blocked i (old j.val)

variable (s : Scale p q k δ) (short : T.card ≤ k)
include s short

theorem avoids {x : Frame n m} (h : Played p.ρ (focus p.A T) a i.val)
    (hit : (localRow (lists p T i a) (P i)).w x ≠ 0)
    (yes : stay p o Y i a x) :
    avoid (forbid p T a i o Y) (decode (focus p.A T i) i x) := by
  have sound : Sound (focus p.A T) (pool p.ρ a i.val i) x i :=
    local_support (fun _ => rfl) (nonempty w h) (cap_nn w i) (bounds w h)
      (s.collisions w short i) hit
  intro j
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((sound.full j.val).mpr j.property)
  have rem := yes.2 j.val
  simp only [next,hv,Option.map_some,move] at rem
  rw [decode,hv,Option.getD_some]
  exact ((blocked w h yes.1 j).2.2 v (mem_inter.mp (sound.source j.val v hv)).1).mp rem

set_option maxHeartbeats 600000 in
theorem survive_step (small : ∀ j, (Y j).card ≤ k) (o : Fin n)
    (h : Played p.ρ (focus p.A T) a i.val) :
    (localRow (lists p T i a) (P i)).pr (stay p o Y i a) ≤
      Real.exp (survivalCost p k i.val) *
      scale (degree (focus p.A T) i.val) (degree (focus p.A T) (i.val+1)) (count Y) := by
  let F := focus p.A T
  let J := F i
  let d := degree F i.val
  let d' := degree F (i.val+1)
  let b := invCap (p.b i.val)
  let S := forbid p T a i o Y
  have bn : 0 ≤ b := cap_nn w i
  have nn : 0 ≤ Law.collisionCost ↥J b := by unfold Law.collisionCost; positivity
  have pos (j : Fin m) : 0 < d j :=
    (Nat.sub_pos_of_lt i.isLt).trans_le (degree_ge _ _ _)
  have upd (j : Fin m) (hj : j ∈ J) : d' j + 1 = d j := by
    rw [show d' j = d j - 1 by unfold d' d; rw [degree_step,ite_eq_left hj]]
    exact Nat.sub_add_cancel (pos j)
  have skip (j : Fin m) (hj : j ∉ J) : d' j = d j := by
    unfold d' d
    rw [degree_step,ite_eq_right hj,Nat.sub_zero]
  by_cases old : kept (p.board a i.val) o Y
  · have sz := (card_le_card (subset_selected p.A T i)).trans short
    have card : (Fintype.card ↥J:ℝ) ≤ k := by exact_mod_cast (by simpa [J,F] using sz :
      Fintype.card ↥J ≤ k)
    have b1 : Law.collisionCost ↥J b ≤ (k:ℝ)^2*b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) card 2) bn
    have ss : totalSize S ≤ (k:ℝ)^2 := by
      have each (j : ↥J) (_ : j ∈ univ) : ((S j).card:ℝ) ≤ k :=
        Nat.cast_le.mpr ((blocked w h old j).2.1.le.trans (small _))
      refine (sum_le_sum each).trans ?_
      rw [sum_const,card_univ,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right card (by positivity)
    have b2 := mul_le_mul_of_nonneg_right ss bn
    have inv (j : Fin m) (hj : j ∈ J) : (d j:ℝ)⁻¹ ≤ b := by
      have eq := degree_eq p.A i.val (subset_selected _ _ _ hj)
      unfold d F
      rw [eq]; exact (rank_low w i j).2
    have law := LocalDraw.projected (J:=J) (count Y) pos upd skip (lists p T i a) S
      (fun j => (h.valid w.rows j.val).size i)
      (fun j => (blocked w h old j).2.1) (fun j => (blocked w h old j).1)
      bn inv (s.collisions w short i) (b2.trans (s.cheap i))
      (localRow (lists p T i a) (P i)) (decode J i) (nonempty w h)
      (distribution _ _ _) (stay p o Y i a) (fun _ => avoids w s short h)
    refine law.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (scale_nn ..))
    change 4 * Law.collisionCost ↥J b * (totalSize S * b) ≤ 4 * ((k:ℝ)^2*b)^2
    rw [mul_assoc,sq ((k:ℝ)^2*b)]
    have sn : 0 ≤ totalSize S := sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (mul_nonneg sn bn) (mul_nonneg (sq_nonneg _) bn)) (by norm_num)
  · have no (x) : ¬ stay p o Y i a x := fun e => old e.1
    have z (x) := bit_no (no x)
    simp only [Law.pr,z,Law.mean_const]
    exact mul_nonneg (Real.exp_pos _).le (scale_nn ..)

end RotaPacking.Main.Local
