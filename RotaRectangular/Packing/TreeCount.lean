module

public import RotaRectangular.Packing.Tree

/-! A labelled tree can be encoded by the root, the parent indices, and
one local neighbour number per vertex. Every connected set admits k!
different labellings, which cancels the superexponential cost of the parents. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Tree

abbrev Code (k : ℕ) (V : Type*) := Fin k × (Fin k → Fin k) × (Fin k → V)

variable {V : Type*} [DecidableEq V] [Fintype V]
  {G : V → Finset V} {k D : ℕ}

def trees (G : V → Finset V) (k : ℕ) : Finset (Code k V) := by
  classical
  exact univ.filter (fun c => Linked G c.1 c.2.1 c.2.2)

omit [DecidableEq V] in
@[simp] theorem mem_trees {c : Code k V} :
    c ∈ trees G k ↔ Linked G c.1 c.2.1 c.2.2 := by classical simp [trees]

omit [Fintype V] in
theorem numbering (pos : 0 < D) (bounded : ∀ v, (G v).card ≤ D) :
    ∃ idx : V → V → Fin D, ∀ v, Set.InjOn (idx v) (G v : Set V) := by
  have em (v : V) : Nonempty (↥(G v) ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by simpa using bounded v)
  let e (v : V) := (em v).some
  let idx (v u : V) := if h : u ∈ G v then e v ⟨u,h⟩ else ⟨0,pos⟩
  refine ⟨idx,fun v => ?_⟩
  intro u hu w hw eq
  have h : e v ⟨u,hu⟩ = e v ⟨w,hw⟩ := by
    simpa only [idx,dite_eq_left (show u ∈ G v from hu),dite_eq_left (show w ∈ G v from hw)]
      using eq
  exact congrArg Subtype.val ((e v).injective h)

omit [DecidableEq V] [Fintype V] in
theorem reconstruct {r : Fin k} {p : Fin k → Fin k} {f g : Fin k → V}
    (hf : Linked G r p f) (hg : Linked G r p g)
    (idx : V → V → Fin D) (inj : ∀ v, Set.InjOn (idx v) (G v : Set V))
    (root : f r = g r) (eq : ∀ i, idx (f (p i)) (f i) = idx (g (p i)) (g i)) :
    f = g := by
  obtain ⟨l,dec⟩ := hf.2.1
  suffices aux : ∀ n, ∀ i, l i < n → f i = g i from funext fun i => aux (l i + 1) i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro i hi
    by_cases ne : i = r
    · simpa [ne] using root
    have par := ih (p i) (by have := dec i ne; omega)
    have hm := hg.2.2 i ne
    have code := eq i
    rw [← par] at hm code
    exact inj _ (hf.2.2 i ne) hm code

theorem trees_card (pos : 0 < D) (bounded : ∀ v, (G v).card ≤ D) (k : ℕ) :
    (trees G k).card ≤ k * (k^k * (Fintype.card V * D^k)) := by
  obtain ⟨idx,inj⟩ := numbering pos bounded
  let encode (c : ↥(trees G k)) : Fin k × (Fin k → Fin k) × V × (Fin k → Fin D) :=
    let f := c.val.2.2
    (c.val.1,c.val.2.1,f c.val.1,fun i => idx (f (c.val.2.1 i)) (f i))
  have unique : Function.Injective encode := by
    rintro ⟨⟨r,p,f⟩,hf⟩ ⟨⟨u,q,g⟩,hg⟩ eq
    simp only [encode,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,root,lab⟩ := eq
    have ff := reconstruct (f:=f) (g:=g) (r:=r) (p:=p)
      ((mem_trees (c:=(r,p,f))).mp hf) ((mem_trees (c:=(r,p,g))).mp hg) idx inj root (congrFun lab)
    exact Subtype.ext (by simp [ff])
  simpa [Fintype.card_prod,Fintype.card_fun] using Fintype.card_le_of_injective encode unique

theorem many_trees {W : Finset V} {H : V → Finset V} (size : W.card = k)
    (c : Connected H W) (B : Code k V → Prop)
    (test : ∀ f : Fin k → V, ∀ r p, Linked H r p f → univ.image f = W →
      Linked G r p f ∧ B (r,p,f)) :
    (k.factorial : ℝ) ≤ ∑ v ∈ trees G k, bit (B v) := by
  obtain ⟨F,inj,spec⟩ := count_labels size
  have wit (u : Equiv.Perm (Fin k)) : ∃ r p, Linked G r p (F u) ∧ B (r,p,F u) := by
    obtain ⟨r,p,h⟩ := c.labels (F u) (spec u).1 (spec u).2
    exact ⟨r,p,test _ r p h (spec u).2⟩
  choose r p hp using wit
  let enc (u : Equiv.Perm (Fin k)) : Code k V := (r u,p u,F u)
  have inj' : Function.Injective enc := fun _ _ eq => inj (congrArg (fun c => c.2.2) eq)
  have sub : univ.image enc ⊆ trees G k := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    exact mem_trees.mpr (hp u).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => bit_nn _))
  rw [sum_image inj'.injOn]
  have yes (u : Equiv.Perm (Fin k)) : bit (B (enc u)) = 1 := bit_yes (hp u).2
  simp [yes,Fintype.card_perm]

variable {Ω : Type*} [Fintype Ω] {P : Law Ω} {A : Ω → Prop} {cost : ℝ}

theorem union_bound (pos : 0 < D) (bounded : ∀ v, (G v).card ≤ D)
    (cn : 0 ≤ cost) (B : Code k V → Ω → Prop)
    (test : ∀ c ∈ trees G k, P.pr (B c) ≤ cost)
    (cover : ∀ a, P.w a ≠ 0 → A a →
      (k.factorial : ℝ) ≤ ∑ c ∈ trees G k, bit (B c a)) :
    P.pr A ≤ k * Real.exp k * (Fintype.card V * (D : ℝ)^k) * cost := by
  have low : (k.factorial : ℝ) * P.pr A ≤ ∑ c ∈ trees G k, P.pr (B c) := by
    simp only [Law.pr]
    rw [← P.mean_scale,← P.mean_sum (trees G k) (fun c a => bit (B c a))]
    apply P.mean_le
    intro a ha
    by_cases h : A a
    · rw [bit_yes h,mul_one]; exact cover a ha h
    · rw [bit_no h,mul_zero]; exact sum_nonneg fun _ _ => bit_nn _
  have up := low.trans (sum_le_sum test)
  rw [sum_const,nsmul_eq_mul] at up
  have card : ((trees G k).card : ℝ) ≤ k * ((k:ℝ)^k * (Fintype.card V * (D:ℝ)^k)) :=
    by exact_mod_cast trees_card pos bounded k
  have fac : (k:ℝ)^k ≤ Real.exp k * k.factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
      (Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k.factorial by positivity)
  refine (up.trans (mul_le_mul_of_nonneg_right card cn)).trans ?_
  calc
    _ ≤ k * (Real.exp k * k.factorial * (Fintype.card V * (D : ℝ)^k)) * cost := by gcongr
    _ = _ := by ring

end RotaPacking.Tree
