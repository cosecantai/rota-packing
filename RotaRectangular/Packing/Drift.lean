module

public import RotaRectangular.Packing.Field

/-! Entrywise change and drift of the normalized matrix. An arbitrary
additional clipping test costs its failure probability times a factor
linear in the rank scale. The factor is still multiplied by the old entry. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaPacking.Column

namespace RotaPacking

theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num

namespace Main

variable {n m l : ℕ} {A : Pattern n m} {ρ : Ranks n m} {S : Board n m}
  {d : Fin m → ℕ} {i o : Fin n} {b δ ε γ : ℝ}
  {Q : Law (Frame n m)} {a : Frame n m} {j : Fin m} {y : Fin n}

def clip (Q : Law (Frame n m)) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (G : Frame n m → Prop) (a : Frame n m) : Matrix (Fin m) (Fin n) ℝ :=
  bit (Q.w a ≠ 0 ∧ G a) • delta ρ S i o a

def loss (b δ ε γ : ℝ) := ε + δ + (1+3*b)*γ

namespace Field

variable (r : Field A ρ S d i Q b δ ε l)
include r

theorem envelope (ha : Q.w a ≠ 0) (o : Fin n) (j : Fin m) (y : Fin n) :
    |delta ρ S i o a j y| ≤ 4/b * (value S o j y + bit (trigger A ρ S i o a j y)) := by
  rw [r.raw ha,abs_mul]
  have h1 := value_nn S o j y
  have h2 := bit_nn (trigger A ρ S i o a j y)
  have h3 := r.pos
  apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (mul_nonneg (bit_nn _) (r.scale j).1.le)]
    exact (mul_le_of_le_one_left (r.scale j).1.le (bit_le _)).trans (r.scale j).2
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (bit_nn _) h1),abs_of_nonneg h2]
    exact add_le_add_left (mul_le_of_le_one_left h1 (bit_le _)) _

theorem mean (o : Fin n) (j : Fin m) (y : Fin n) :
    |Q.mean (fun a => delta ρ S i o a j y)| ≤ 4/b * (ε+δ) * value S o j y := by
  let V := value S o j y
  let T (a : Frame n m) := trigger A ρ S i o a j y
  let E (a : Frame n m) := a.2.1 = true
  have pos := r.pos
  have ne := r.rate.err_nn
  have nd := r.rate.fail_nn
  have nv : 0 ≤ V := value_nn S o j y
  rw [Q.mean_congr (fun _ ha => r.raw ha o j y),Law.mean_scale,Law.mean_sub,Law.mean_mul]
  change |(bit (j ∈ A i) * ((d j:ℝ)-1)⁻¹) * (Q.pr E * V - Q.pr T)| ≤ 4/b*(ε+δ)*V
  by_cases hj : j ∈ A i
  · rw [bit_yes hj,one_mul,abs_mul,abs_of_pos (r.scale j).1,mul_assoc (4/b)]
    apply mul_le_mul (r.scale j).2 _ (abs_nonneg _) (by positivity)
    have tests : 1 - Q.pr E ≤ δ := by
      rw [← Q.pr_compl]
      simpa [E] using r.rate.stopped
    have miss : |Q.pr E * V - V| ≤ δ*V := by
      rw [← sub_one_mul,abs_mul,abs_of_nonneg nv,abs_of_nonpos (sub_nonpos.mpr (Q.pr_le_one _))]
      exact mul_le_mul_of_nonneg_right (by linarith) nv
    have one : |Q.pr T - V| ≤ ε * V := by
      by_cases hy : y ∈ (S j).live o
      · have ok := ((r.valid j).preimage i hy).1
        simpa [T,trigger,hj,hy,V,r.live_value hy,(r.valid j).size] using r.rate.single j hj _ ok
      · simp [T,trigger,hy,V,value,weights,Law.pr]
    have h := abs_sub_le (Q.pr E * V) V (Q.pr T)
    rw [abs_sub_comm V] at h
    linarith
  · rw [bit_no hj,zero_mul,zero_mul,abs_zero]
    positivity

theorem absolute (ha : Q.w a ≠ 0) (o : Fin n) (j : Fin m) (y : Fin n) :
    |delta ρ S i o a j y| ≤ 4/b * (1+3*b) * value S o j y := by
  have h := r.pos
  refine (r.envelope ha o j y).trans ?_
  rw [mul_assoc (4/b),add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  by_cases t : trigger A ρ S i o a j y
  · rw [bit_yes t]; exact r.live_lower t.2.1
  · rw [bit_no t]; exact mul_nonneg (by positivity) (value_nn ..)

theorem clipped {G : Frame n m → Prop} (bad : Q.pr (fun a => ¬ G a) ≤ γ)
    (o : Fin n) (j : Fin m) (y : Fin n) :
    |Q.mean (fun a => clip Q ρ S i o G a j y)| ≤ 4/b * loss b δ ε γ * value S o j y := by
  let V := value S o j y
  let c := 4/b * (1+3*b) * V
  have h := r.pos
  have nv : 0 ≤ V := value_nn S o j y
  have nc : 0 ≤ c := by unfold c; positivity
  have err (a : Frame n m) (ha : Q.w a ≠ 0) :
      |clip Q ρ S i o G a j y - delta ρ S i o a j y| ≤ c * bit (¬ G a) := by
    by_cases ok : G a
    · simp [clip,ok,ha]
    · simpa [clip,ok,c,V] using r.absolute ha o j y
  have err' := Q.mean_error err
  rw [Law.mean_scale] at err'
  have tri := abs_sub_le (Q.mean (fun a => clip Q ρ S i o G a j y))
    (Q.mean (fun a => delta ρ S i o a j y)) 0
  simp only [sub_zero] at tri
  have small := mul_le_mul_of_nonneg_left bad nc
  unfold Law.pr c V at small
  unfold c V at err'
  unfold loss
  linarith [r.mean o j y]

end Field
end Main
end RotaPacking
