module

public import RotaRectangular.Packing.DistinctCauses

/-! The right-vertex loss probability. A deterministic overlap bound
limits the number of columns with any one label. The remaining
tuples are handled by the interleaved comparison. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking.Late

variable {n m k t : ℕ} {p : Run n m} {d : Scheme n} {o y : Fin n}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {δ : ℕ → ℝ}
  {r B β b : ℝ} {a : Log n m} {z : Book d.h m}

def overlap (p : Run n m) (d : Scheme n) (o y : Fin n) (b : ℝ) (a : Log n m) :=
  ∀ i, i ≠ o → 0 < d.h i →
    ((common p o y (holesAt p.A o ∩ holesAt p.A i) a).card:ℝ) ≤ 2*b

def rightCost (n t : ℕ) (B β z : ℝ) :=
  4 * (4000 * (B*β))^t + (n:ℝ)^t * Real.exp (-(z^3)/2)

theorem right_account (A : Pattern n m) (o : Fin n) (t : ℕ) (B β z : ℝ)
    (rp : 2000 ≤ r) (pos : 0 < Main.density A o*r) :
    ((holesAt A o).card / (Main.density A o*r/2000))^t *
      (2 * ((2 * (2*r/n)^t) * (B*β)^t) + Real.exp (-(z^3)/2)) ≤ rightCost n t B β z := by
  have rn : 0 < r := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast o.isLt.pos
  have eq : (holesAt A o).card / (Main.density A o*r/2000) = 2000*(n:ℝ)/r := by
    have ap := pos_of_mul_pos_left pos rn.le
    unfold Main.density fraction at ap ⊢
    have hp := (div_pos_iff_of_pos_right np).mp ap
    field_simp
  have scale : 2000*(n:ℝ)/r * (2*r/n) = 4000 := by field_simp; ring
  have le : 2000*(n:ℝ)/r ≤ n := by
    rw [div_le_iff₀ rn,mul_comm]
    exact mul_le_mul_of_nonneg_left rp np.le
  rw [eq,mul_add,rightCost]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) le t) (Real.exp_pos _).le)
  have raised := congrArg (fun x : ℝ => x^t) scale
  rw [mul_pow] at raised
  rw [mul_pow 4000,← raised]
  ring

variable (w : Calibrated p q P)
include w

theorem limited_cause (ok : p.Success a) (hit : ((stage p a).post d (usable p a)).w z ≠ 0)
    (few : overlap p d o y b a) (nn : 0 ≤ b) :
    Tuples.limited (lostCol p d o y (a,z)) (labels p d o y (a,z)) (2*b) := by
  intro i
  let S := (lostCol p d o y (a,z)).filter fun j => labels p d o y (a,z) j = i
  rcases S.eq_empty_or_nonempty with empty|⟨j,hj⟩
  · change (S.card:ℝ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    positivity
  have label (l) (hl : l ∈ S) : (stage p a).deletes z o y l i := by
    obtain ⟨lost,eq⟩ := mem_filter.mp hl
    rw [← eq]
    exact Stage.cause_spec (Stage.post_clean hit l) (ok.played.valid w.rows l) lost
  obtain ⟨lt,_,u,hu,_⟩ := label j hj
  have ne : i ≠ o := fun e => lt.ne (congrArg Fin.val e)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (few i ne hu.pos)
  intro l hl
  obtain ⟨hole,removed⟩ := mem_filter.mp (show l ∈ (stage p a).missing z o y from
    (mem_filter.mp hl).1)
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨hole,(label l hl).2.1⟩,(mem_sdiff.mp removed).1⟩

theorem right_tail (s : Scale p q k δ) (height : Heights p.A r) (cost : costSmall p k)
    (cells : ∀ i, 0 < d.h i → CellScale p q d k β i) (nn : 0 ≤ β)
    (budget : within p.A d B) (bp : 0 ≤ B) (few : t ≤ k) (one : 1 ≤ k)
    (rp : 2000 ≤ r) (pos : 0 < Main.density p.A o*r)
    (bn : 0 ≤ b) (charge : 4000*t*b ≤ Main.density p.A o*r) (y : Fin n) :
    (outcomeLaw p d).pr (fun x => p.Success x.1 ∧ overlap p d o y b x.1 ∧
      Main.density p.A o*r/1000 < (lostCol p d o y x).card) ≤ rightCost n t B β p.z := by
  have rpos := height.pos
  refine le_trans ?_ (right_account p.A o t B β p.z rp pos)
  refine Tuples.right_loss (lost:=lostCol p d o y) (cause:=labels p d o y)
    (b:=2*b) (by positivity) (by positivity) (by positivity) (by positivity)
    (Real.exp_pos _).le ?_ ?_
  · rintro ⟨a,z⟩ hit ⟨ok,small,big⟩
    have support : ((stage p a).post d (usable p a)).w z ≠ 0 :=
      fun no => hit (mul_eq_zero_of_right _ no)
    refine ⟨filter_subset _ _,limited_cause w ok support small bn,?_⟩
    linarith only [charge,big,pos]
  · intro f _ inj
    refine (Law.pr_mono _ ?_).trans
      (distinct_prob w s height cost cells nn budget bp few one o y inj)
    exact fun _ h => ⟨h.1.1,h.2⟩

end RotaPacking.Late
