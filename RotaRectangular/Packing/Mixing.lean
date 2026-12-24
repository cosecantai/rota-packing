module

public import RotaRectangular.Packing.Switch
public import Mathlib.Combinatorics.Hall.Finite
public import RotaRectangular.MatrixRectangular

/-! The centered operator bound for the weighted matching matrix
gives mixing of every directed walk obtained by permuting its columns. -/

@[expose] public section
noncomputable section
open Finset Matrix RotaRectangular.TraceBound

namespace RotaPacking.Walk

variable {E Y : Type*} [Fintype E] [Fintype Y] [DecidableEq E] [DecidableEq Y]
  {P : Matrix E Y ℝ} {W : Matrix E E ℝ} {B J ε q : ℝ} {h : ℕ}

def flat (E Y : Type*) (J : ℝ) : Matrix E Y ℝ := Matrix.of fun _ _ => J

structure Stochastic (P : Matrix E Y ℝ) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1
  col : ∀ j, ∑ i, P i j = 1

structure Regular (P : Matrix E Y ℝ) (B J : ℝ) : Prop extends Stochastic P where
  entry : ∀ i j, P i j ≤ B
  center : controls (P - flat E Y J) (1/4)
  stationary : Fintype.card E * J = 1
  mass : 0 < J
  bound : 0 ≤ B

omit [DecidableEq E] [DecidableEq Y] in
theorem Stochastic.direct (s : Stochastic P) (M : E ≃ Y) : Stochastic (directed P M) := by
  refine ⟨fun i j => s.nn i (M j),fun i => ?_,fun j => s.col (M j)⟩
  exact (M.sum_comp (P i)).trans (s.row i)

omit [DecidableEq E] [DecidableEq Y] in
theorem direct_center (M : E ≃ Y) (norm : controls (P - flat E Y J) q) :
    controls (directed P M - flat E E J) q := by
  intro v
  let w := v ∘ M.symm
  have eq : (directed P M - flat E E J) *ᵥ v = (P - flat E Y J) *ᵥ w := by
    ext i
    unfold mulVec dotProduct
    exact Fintype.sum_equiv M _ _ (fun j => by simp [directed,flat,w])
  have dot : v ⬝ᵥ v = w ⬝ᵥ w := Fintype.sum_equiv M _ _ (fun j => by simp [w])
  rw [eq,dot]
  exact norm w

theorem Stochastic.power_bound (s : Stochastic W) (upper : ∀ i j, W i j ≤ B)
    (k : ℕ) (pos : 0 < k) (x y : E) : (W ^ k) x y ≤ B := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases eq : k = 0
    · subst k
      simpa using upper x y
    rw [pow_succ',Matrix.mul_apply]
    calc
      _ ≤ ∑ j, W x j * B := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (ih (by omega) j) (s.nn _ _)
      _ = B := by rw [← sum_mul,s.row,one_mul]

omit [DecidableEq E] in
theorem Stochastic.left (s : Stochastic W) (J : ℝ) :
    W * flat E E J = flat E E J := by
  ext i j
  simp [Matrix.mul_apply,flat,← sum_mul,s.row]

omit [DecidableEq E] in
theorem Stochastic.right (s : Stochastic W) (J : ℝ) :
    flat E E J * W = flat E E J := by
  ext i j
  simp [Matrix.mul_apply,flat,← mul_sum,s.col]

theorem Stochastic.pow_left (s : Stochastic W) (J : ℝ) (k : ℕ) :
    W^k * flat E E J = flat E E J := by
  induction k with
  | zero => rw [pow_zero,one_mul]
  | succ k ih => rw [pow_succ,mul_assoc,s.left,ih]

theorem Stochastic.centered (s : Stochastic W) (mass : Fintype.card E * J = 1)
    (k : ℕ) (pos : 0 < k) : (W - flat E E J)^k = W^k - flat E E J := by
  have id : flat E E J * flat E E J = flat E E J := by
    ext i j
    simp only [Matrix.mul_apply,flat,of_apply,sum_const,card_univ,nsmul_eq_mul]
    rw [← mul_assoc,mass,one_mul]
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : k = 0
    · subst k
      simp
    rw [pow_succ,pow_succ,ih (by omega),sub_mul,mul_sub,mul_sub,
      s.pow_left,s.right,id,sub_self,sub_zero]

theorem controls_power (hc : controls W (q^2)) (k : ℕ) :
    controls (W^k) ((q^k)^2) := by
  intro v
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,pow_succ' q,mul_pow,mul_assoc]
    exact (hc _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

theorem controls_entry (hc : controls W (q^2)) (nn : 0 ≤ q) (i j : E) : |W i j| ≤ q := by
  have le := hc (Pi.single j 1)
  rw [Matrix.mulVec_single_one,dotProduct_single_one,Pi.single_eq_same,mul_one] at le
  have sq : W i j * W i j ≤ q^2 :=
    le_trans (single_le_sum (fun a _ => mul_self_nonneg (W a j)) (mem_univ i)) le
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

omit [DecidableEq Y] in
theorem Regular.mixed (r : Regular P B J) (M : E ≃ Y)
    (hp : 0 < h) (he : (1/2 : ℝ)^h ≤ ε) (err : ε ≤ J) :
    Mixed (directed P M) B J ε h := by
  have s := r.toStochastic.direct M
  refine ⟨s.nn,s.power_bound (fun i j => r.entry i (M j)),?_,err,r.bound,r.mass.le⟩
  intro k hk i j
  have hc : controls (directed P M - flat E E J) ((1/2 : ℝ)^2) := by
    rw [show (1/2 : ℝ)^2 = 1/4 by norm_num]
    exact direct_center M r.center
  have le := controls_entry (controls_power hc k) (by positivity) i j
  rw [s.centered r.stationary k (hp.trans_le hk),Matrix.sub_apply] at le
  exact le.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) hk).trans he)

omit [DecidableEq E] [DecidableEq Y] in
theorem Stochastic.same_size (s : Stochastic P) : Fintype.card E = Fintype.card Y := by
  have eq : (Fintype.card E : ℝ) = Fintype.card Y := by
    calc
      _ = ∑ i, ∑ j, P i j := by simp [s.row]
      _ = _ := by rw [sum_comm (f := fun i j => P i j)]; simp [s.col]
  exact_mod_cast eq

omit [DecidableEq E] in
theorem Stochastic.positive (s : Stochastic P) :
    ∃ M : E ≃ Y, 0 < matchingWeight P M := by
  classical
  let A (i : E) := univ.filter fun j => 0 < P i j
  have hall (S : Finset E) : S.card ≤ (S.biUnion A).card := by
    let D := S.biUnion A
    have row (i : E) (hi : i ∈ S) : ∑ j ∈ D, P i j = 1 := by
      refine (sum_subset (subset_univ D) ?_).trans (s.row i)
      exact fun j _ hn => le_antisymm (le_of_not_gt (fun pos =>
        hn (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,pos⟩⟩))) (s.nn i j)
    have col (j : Y) : ∑ i ∈ S, P i j ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => s.nn i j)).trans_eq
        (s.col j)
    have le : (S.card : ℝ) ≤ D.card := by
      calc
        _ = ∑ i ∈ S, ∑ j ∈ D, P i j := by rw [sum_congr rfl row]; simp
        _ ≤ ∑ _j ∈ D, (1 : ℝ) := by
          rw [sum_comm (f := fun i j => P i j)]
          exact sum_le_sum (fun j _ => col j)
        _ = _ := by simp
    exact_mod_cast le
  obtain ⟨f,hf,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  let M := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,s.same_size⟩)
  exact ⟨M,prod_pos (fun i _ => (mem_filter.mp (ok i)).2)⟩

end RotaPacking.Walk
