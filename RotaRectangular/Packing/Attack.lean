module

public import RotaRectangular.Packing.Causes
public import RotaRectangular.Packing.LeftTail
public import RotaRectangular.Packing.RightLoss

/-! A designated loss is bounded by summing P16 over one cell.
Distinct cause rows allow us to multiply these estimates without any
conditional independence among different cells of a row. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 2048
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking.Late

variable {n m k t : ℕ} {p : Run n m} {d : Scheme n} {o y : Fin n}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {δ : ℕ → ℝ} {r B β : ℝ}
  {f : Fin t → Fin m} {T : Finset (Fin m)}

def attack (p : Run n m) (d : Scheme n) (o y : Fin n) (a : Log n m) (j : Fin m)
    (i : Fin n) (z : Trace d m) (x : Step d m) :=
  j ∈ holesAt p.A i ∧ ∃ u < d.h i, Seq.get (x.2 i j) u =
    some ((stage p a).target (snd z) j i o y u (Seq.take u (x.2 i j)))

def survive (p : Run n m) (o y : Fin n) (T : Finset (Fin m)) :=
  Local.final p o (onSet T {y})

def attacked (p : Run n m) (d : Scheme n) (o y : Fin n) (f : Fin t → Fin m)
    (a : Log n m) (z : Trace d m) :=
  survive p o y (univ.image f) a ∧ Tuples.simultaneous f (attack p d o y a) z

variable (w : Calibrated p q P) (cells : ∀ i, 0 < d.h i → CellScale p q d k β i)
    (nn : 0 ≤ β)
include w cells nn

theorem attack_rate (short : T.card ≤ k) (o y : Fin n) (a : Log n m)
    (j : Fin m) (i : Fin n) (z : Trace d m) :
    (pairKernel p d T a i.val (Seq.take i.val z)).pr
      (attack p d o y a j i (Seq.take i.val z)) ≤ (charge p.A d.h j i:ℝ) * β := by
  by_cases hole : j ∈ holesAt p.A i
  · by_cases pos : 0 < d.h i
    · let F := (stage p a).target (snd (Seq.take i.val z)) j i o y
      have bound := (pair_cap w (cells i pos) short nn hole a z).any F
      rw [Law.pr_map] at bound
      rw [charge,ite_eq_left hole]
      exact (Law.pr_mono _ fun _ h => h.2).trans bound
    · simp [attack,Nat.eq_zero_of_not_pos pos,charge,hole,Law.pr]
  · simp [attack,hole,charge,Law.pr]

theorem local_deletions (s : Scale p q k δ) (height : Heights p.A r) (cost : costSmall p k)
    (budget : within p.A d B) (bp : 0 ≤ B) (few : t ≤ k) (one : 1 ≤ k)
    (o y : Fin n) (inj : Function.Injective f) :
    (combined p P d (univ.image f)).pr (fun x => attacked p d o y f x.1 x.2) ≤
      (2 * (2*r/n)^t) * (B*β)^t := by
  let T := univ.image f
  have len : T.card = t := by simp [T,card_image_of_injective _ inj]
  have short : T.card ≤ k := len.trans_le few
  have live := survival w s short height cost o (Y:=onSet T {y})
    (fun _ no => ite_eq_right no) (onSet_size _ (by simpa using one))
  rw [onSet_card,len,card_singleton,mul_one] at live
  let prob (j : Fin m) (i : Fin n) := (charge p.A d.h j i:ℝ) * β
  have pay (x : Fin t) : ∑ i, prob (f x) i ≤ B*β := by
    have bd := budget (f x)
    rw [offset_full,Nat.cast_sum] at bd
    unfold prob
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right bd nn
  exact Tuples.local_loss (law (refKernel p P T)) (pairKernel p d T) f
    (survive p o y T) (attack p d o y) (fun _ _ => mul_nonneg (Nat.cast_nonneg _) nn)
    (mul_nonneg bp nn) pay live (fun a _ _ x i z _ =>
      attack_rate w cells nn short o y a (f x) i z)

end RotaPacking.Late
