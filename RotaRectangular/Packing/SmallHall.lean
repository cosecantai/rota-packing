module

public import RotaRectangular.Packing.RowSample

/-! The smaller Hall witnesses. Weighting every forced tree edge by
D/100 leaves at most a fraction 4/5 in the aggregate sampling estimate. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaPacking.Padded RotaPacking.Tree

namespace RotaPacking.Bipartite

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {G : X → Finset Y} {h s k Δ : ℕ} {w D : ℝ}

def badSize (s : ℕ) (a : Draws h X Y) :=
  ∃ S : Finset X, S.card = s ∧ Minimal (picked a) S

def treeEvent (s : ℕ) (c : Code k (X ⊕ Y)) (a : Draws h X Y) :=
  let f := c.2.2
  (left f).card = s ∧ (right f).card + 1 = s ∧
    ∀ x ∈ left f, required c.1 c.2.1 f x ⊆ picked a x ∧ picked a x ⊆ right f

def smallDensity (G : X → Finset Y) (s : ℕ) (D : ℝ) :=
  ∀ S : Finset X, S.card = s → ∀ Z : Finset Y, Z.card + 1 = s →
    edges G S Z ≤ 7/10 * D * s

theorem bad_trees (hw : 0 < w) (size : k + 1 = 2*s)
    (a : Draws h X Y) (ha : (rowLaw hw G h).w a ≠ 0) (bad : badSize s a) :
    (k.factorial : ℝ) ≤ ∑ c ∈ trees (adj G) k, bit (treeEvent s c a) := by
  obtain ⟨S,hs,m⟩ := bad
  have card : (S.disjSum (S.biUnion (picked a))).card = k := by
    rw [card_disjSum]
    have := m.deficit
    omega
  apply many_trees card m.connected
  intro f r p hf onto
  have L : left f = S := by simp [left,onto]
  have R : right f = S.biUnion (picked a) := by simp [right,onto]
  refine ⟨⟨hf.1,hf.2.1,fun i ne => adj_mono (picked_sub ha) _ (hf.2.2 i ne)⟩,?_⟩
  change (left f).card = s ∧ (right f).card + 1 = s ∧
    ∀ x ∈ left f, required r p f x ⊆ picked a x ∧ picked a x ⊆ right f
  rw [L,R,m.deficit]
  exact ⟨hs,hs,fun x hx => ⟨required_sub hf x,fun _ hy => mem_biUnion.mpr ⟨x,hx,hy⟩⟩⟩

theorem single_tree (hw : 0 < w) (room : roomFor G h w)
    (pos : 0 < D) (floor : roomFor G h (9/10 * D))
    (density : smallDensity G s D) (size : k + 1 = 2*s)
    (c : Code k (X ⊕ Y)) (hc : c ∈ trees (adj G) k) :
    (rowLaw hw G h).pr (treeEvent s c) ≤ Real.exp (-(h * (s : ℝ) / 5)) / (D/100)^(k-1) := by
  obtain ⟨r,p,f⟩ := c
  have link : Linked (adj G) r p f := mem_trees.mp hc
  by_cases both : (left f).card = s ∧ (right f).card + 1 = s
  · have edge := density _ both.1 _ both.2
    have e : ((k-1 : ℕ) : ℝ) ≤ 2*s := by exact_mod_cast (show k-1 ≤ 2*s by omega)
    have cp : 0 < D/100 := by positivity
    have m : 0 < 9/10 * D := by positivity
    rw [le_div_iff₀ (pow_pos cp _),mul_comm]
    have up := forced_row hw room m floor cp.le (left f) (right f) (required r p f)
    rw [required_card link,both.1] at up
    refine (mul_le_mul_of_nonneg_left (Law.pr_mono _ (fun _ he => he.2.2)) (pow_pos cp _).le).trans
      (up.trans (Real.exp_le_exp.mpr ?_))
    have bound : (edges G (left f) (right f) + D/100 * ((k-1 : ℕ):ℝ)) / (9/10 * D) ≤
        4/5 * s := by
      rw [div_le_iff₀ m]
      linarith [mul_le_mul_of_nonneg_left e pos.le]
    linarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) h)]
  · have no (a : Draws h X Y) : ¬ treeEvent s (r,p,f) a := fun h => both ⟨h.1,h.2.1⟩
    simp only [Law.pr,bit_no (no _),Law.mean_const]
    positivity

theorem small_cost (pos : 0 < D) (deg : (Δ : ℝ) ≤ 3 * D) (size : k + 1 = 2*s)
    (many : 1000 ≤ h) (n : ℕ) :
    k * Real.exp k * (n * (Δ : ℝ)^k) * (Real.exp (-(h * (s : ℝ) / 5)) / (D/100)^(k-1)) ≤
      n * D * Real.exp (-(10 * (s : ℝ))) := by
  have cp : 0 < D/100 := by positivity
  have kp : 0 < k := by omega
  have dk : (Δ : ℝ)^k ≤ (300:ℝ)^k * (D/100)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have kexp : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k:ℝ)]
  have big : (300:ℝ) ≤ Real.exp 10 := by
    have h1 := pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by
      linarith [Real.add_one_le_exp (1:ℝ)]) 10
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1
    linarith
  have e : (300:ℝ)^k ≤ Real.exp (k * (10:ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) big k
  have drop : Real.exp k * Real.exp k * Real.exp (k * (10:ℝ)) * Real.exp (-(h * (s:ℝ)/5)) ≤
      Real.exp (-(10 * (s : ℝ))) := by
    simp only [← Real.exp_add,Real.exp_le_exp]
    have kr : (k:ℝ) ≤ 2 * s := by exact_mod_cast (show k ≤ 2*s by omega)
    have hr : (1000:ℝ) ≤ h := by exact_mod_cast many
    linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) s)]
  have eq : (D/100)^k = (D/100)^(k-1) * (D/100) := by
    rw [← pow_succ,Nat.sub_add_cancel kp]
  calc
    _ ≤ Real.exp k * Real.exp k * (n * (Real.exp (k*(10:ℝ)) * (D/100)^k)) *
        (Real.exp (-(h * (s : ℝ) / 5)) / (D/100)^(k-1)) := by
      have bd := dk.trans (mul_le_mul_of_nonneg_right e (pow_pos cp k).le)
      gcongr
    _ = n * (D/100) *
        (Real.exp k * Real.exp k * Real.exp (k*(10:ℝ)) * Real.exp (-(h * (s:ℝ)/5))) := by
      rw [eq]
      field_simp
    _ ≤ _ := by gcongr; linarith

theorem small_hall (hw : 0 < w) (room : roomFor G h w)
    (pos : 0 < D) (floor : roomFor G h (9/10 * D))
    (density : smallDensity G s D) (sp : 0 < s) (many : 1000 ≤ h)
    (dp : 0 < Δ) (deg : (Δ : ℝ) ≤ 3 * D) (bounded : ∀ v, (adj G v).card ≤ Δ) :
    (rowLaw hw G h).pr (badSize s) ≤
      Fintype.card (X ⊕ Y) * D * Real.exp (-(10 * (s : ℝ))) := by
  have size : 2*s - 1 + 1 = 2*s := by omega
  exact (Tree.union_bound dp bounded (by positivity) (treeEvent (h:=h) s)
    (single_tree hw room pos floor density size) (bad_trees hw size)).trans
    (small_cost pos deg size many _)

end RotaPacking.Bipartite
