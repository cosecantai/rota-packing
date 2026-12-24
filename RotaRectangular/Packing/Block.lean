module

public import RotaRectangular.Packing.Triggers
public import RotaRectangular.Packing.RectPaths

/-! The restricted deletion matrix satisfies both moment estimates.
Changing the row or token index type only requires injectivity. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound RotaPacking.Norm

namespace RotaPacking.Main

variable {n m l k : ℕ} {A : Pattern n m} {ρ : Ranks n m} {S : Board n m}
  {d : Fin m → ℕ} {i o : Fin n} {b δ ε γ u : ℝ}
  {Q : Law (Frame n m)} {a : Frame n m} {G : Frame n m → Prop}
  {X Y : Type} [Fintype X] [Fintype Y] {f : X → Fin m} {g : Y → Fin n}

def veil (A : Pattern n m) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (f : X → Fin m) (g : Y → Fin n) (a : Frame n m) :=
  of fun x y => bit (trigger A ρ S i o a (f x) (g y))

def block (Q : Law (Frame n m)) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (G : Frame n m → Prop) (f : X → Fin m) (g : Y → Fin n) (a : Frame n m) :=
  (clip Q ρ S i o G a).submatrix f g

theorem bit_idem (p : Prop) : bit p * bit p = bit p := by
  by_cases h : p <;> simp [h]

omit [Fintype Y] in
theorem veil_sum (A : Pattern n m) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (f : X → Fin m) (g : Y → Fin n) (a : Frame n m) (y : Y) :
    ∑ x, veil A ρ S i o f g a x y = ((deleted A ρ S i o f (g y) a).card:ℝ) := by
  classical
  simp [veil,deleted,bit]

omit [Fintype X] in
theorem veil_row (A : Pattern n m) (ρ : Ranks n m) (S : Board n m) (i o : Fin n)
    (f : X → Fin m) (g : Y → Fin n) (a : Frame n m) (x : X) :
    ∑ y, veil A ρ S i o f g a x y = ((removed A ρ S i o (f x) g a).card:ℝ) := by
  classical
  simp [veil,removed,bit]

namespace Field

variable (r : Field A ρ S d i Q b δ ε l)
include r

omit [Fintype X] [Fintype Y] in
theorem veil_moments (o : Fin n) (f : X → Fin m) (inj : Function.Injective g) :
    Moments Q ((value S o).submatrix f g) (veil A ρ S i o f g) := by
  refine ⟨fun x y => value_nn ..,fun _ _ _ => bit_idem _,fun x y => r.coarse ..,?_⟩
  intro x y z ne
  have zero (a : Frame n m) : veil A ρ S i o f g a x z * veil A ρ S i o f g a x y = 0 := by
    simp only [veil,of_apply,← bit_and]
    exact bit_no (fun both => ne (inj (r.unique a both.1 both.2)))
  simp only [zero,Law.mean_const]
  exact mul_nonneg (mul_nonneg (by norm_num) (value_nn ..)) (value_nn ..)

omit [Fintype X] [Fintype Y] in
theorem veil_transpose (enough : 1 ≤ l) (o : Fin n) (inj : Function.Injective f)
    (g : Y → Fin n) :
    Moments Q ((value S o).submatrix f g)ᵀ (fun a => (veil A ρ S i o f g a)ᵀ) := by
  refine ⟨fun _ _ => value_nn ..,fun _ _ _ => bit_idem _,fun _ _ => r.coarse ..,?_⟩
  intro y x z ne
  simp only [transpose_apply,veil,of_apply,← bit_and]
  exact r.pair enough o (inj.ne ne) (g y)

omit [Fintype X] [Fintype Y] in
theorem veil_envelope (o : Fin n) (G : Frame n m → Prop) (f : X → Fin m) (g : Y → Fin n)
    (a : Frame n m) (x : X) (y : Y) :
    |block Q ρ S i o G f g a x y| ≤
      4/b * (value S o (f x) (g y) + veil A ρ S i o f g a x y) := by
  by_cases ok : Q.w a ≠ 0 ∧ G a
  · simp only [block,submatrix_apply,clip,bit_yes ok,one_smul]
    exact r.envelope ok.1 ..
  · simp only [block,submatrix_apply,clip,bit_no ok,zero_smul,Matrix.zero_apply,abs_zero]
    have p := r.pos
    exact mul_nonneg (by positivity) (add_nonneg (value_nn ..) (bit_nn _))

theorem block_drift (bad : Q.pr (fun a => ¬ G a) ≤ γ) (nu : 0 ≤ u)
    (rows : ∀ x, ∑ y, value S o (f x) (g y) ≤ u)
    (cols : ∀ y, ∑ x, value S o (f x) (g y) ≤ u) :
    controls (average Q (block Q ρ S i o G f g)) ((4/b * loss b δ ε γ * u)^2) := by
  rw [mul_pow _ u, sq u]
  have p := r.pos
  have nd := r.rate.fail_nn
  have ne := r.rate.err_nn
  have ng := (Q.pr_nn _).trans bad
  exact scaled (B:=(value S o).submatrix f g) (fun x y => r.clipped bad _ _ _)
    rows cols (by unfold loss; positivity) nu

theorem block_jump (G : Frame n m → Prop)
    (small : ∀ a, G a → ∀ y, (deleted A ρ S i o f (g y) a).card ≤ k)
    (inj : Function.Injective g) (su : u ≤ 2)
    (rows : ∀ x, ∑ y, value S o (f x) (g y) ≤ u)
    (cols : ∀ y, ∑ x, value S o (f x) (g y) ≤ u) (a : Frame n m) :
    controls (block Q ρ S i o G f g a) ((4/b)^2 * (3*(2+k))) := by
  by_cases ok : Q.w a ≠ 0 ∧ G a
  · let B := (value S o).submatrix f g + veil A ρ S i o f g a
    have p := r.pos
    refine scaled (B:=B) (r.veil_envelope o G f g a) ?_ ?_ (by positivity) (by norm_num)
    · intro x
      simp only [B,Matrix.add_apply,submatrix_apply,sum_add_distrib,veil_row]
      have e : ((removed A ρ S i o (f x) g a).card:ℝ) ≤ 1 := by
        exact_mod_cast r.one_loss o (f x) inj a
      linarith [rows x]
    · intro y
      simp only [B,Matrix.add_apply,submatrix_apply,sum_add_distrib,veil_sum]
      exact add_le_add ((cols y).trans su) (Nat.cast_le.mpr (small a ok.2 y))
  · have eq : block Q ρ S i o G f g a = 0 := by
      ext x y
      simp [block,clip,ok]
    rw [eq]
    exact Norm.zero (by positivity)

theorem block_rect (bad : Q.pr (fun a => ¬ G a) ≤ γ)
    (small : ∀ a, G a → ∀ y, (deleted A ρ S i o f (g y) a).card ≤ k)
    (ij : Function.Injective f) (ig : Function.Injective g)
    (nu : 0 ≤ u) (su : u ≤ 2)
    (rows : ∀ x, ∑ y, value S o (f x) (g y) ≤ u)
    (cols : ∀ y, ∑ x, value S o (f x) (g y) ≤ u)
    (enough : 1 ≤ l) (cost : loss b δ ε γ ≤ 1)
    {μ v L : ℝ} (hm : 4/b * loss b δ ε γ * u ≤ μ)
    (hv : (4/b)^2*(7502*u) ≤ v) (hj : 16/b * Real.sqrt (2+k) ≤ L) :
    Seq.Rect Q (block Q ρ S i o G f g) μ v L := by
  have p := r.pos
  have nd := r.rate.fail_nn
  have ne := r.rate.err_nn
  have ng := (Q.pr_nn _).trans bad
  have cn : 0 ≤ loss b δ ε γ := by unfold loss; positivity
  have av := r.block_drift bad nu rows cols
  have bound := r.veil_envelope o G f g
  refine ⟨grow av (pow_le_pow_left₀ (by positivity) hm 2),?_,?_,?_⟩
  · intro a
    have e := Norm.sub (r.block_jump G small ig su rows cols a) av
    refine grow e (le_trans ?_ (pow_le_pow_left₀ (by positivity) hj 2))
    have low : (4/b*loss b δ ε γ*u)^2 ≤ (4/b*2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) cost) su nu (by positivity)
    rw [mul_pow (16/b),Real.sq_sqrt (by positivity)]
    have eq : 16/b = 4*(4/b) := by ring
    rw [eq]
    linarith [sq_nonneg (4/b),mul_nonneg (sq_nonneg (4/b)) (Nat.cast_nonneg (α:=ℝ) k)]
  · intro w
    have e := (r.veil_moments o f ig).variance (D:=block Q ρ S i o G f g)
      (h:=4/b) (fun a _ => bound a) (fun x => (rows x).trans su) cols w
    exact e.trans (mul_le_mul_of_nonneg_right hv (dot_nn _))
  · intro w
    have e := (r.veil_transpose enough o ij g).variance
      (D:=fun a => (block Q ρ S i o G f g a)ᵀ) (h:=4/b)
      (fun a _ x y => bound a y x) (fun y => (cols y).trans su) rows w
    exact e.trans (mul_le_mul_of_nonneg_right hv (dot_nn _))

end Field
end RotaPacking.Main
