module

public import RotaRectangular.Packing.Walk

/-! Switching a matching along a simple cycle. Rotation is a product
of transpositions with the anchor, so reversing the internal vertex
sequence gives the inverse permutation even before restricting to
simple paths. -/

@[expose] public section
noncomputable section
open Finset Matrix

namespace RotaPacking.Walk

variable {E Y : Type*} {d : ℕ} {F : Finset E} {x y : E} {p : Fin d → E}

def back (p : Fin d → E) (i : Fin d) := p i.rev

@[simp] theorem back_back (p : Fin d → E) : back (back p) = p := by
  funext i
  exact congrArg p (Fin.rev_involutive i)

theorem ofFn_back (p : Fin d → E) :
    List.ofFn (back p) = (List.ofFn p).reverse := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_reverse h2,List.getElem_ofFn,List.getElem_ofFn]
  apply congrArg p
  ext
  simp [Fin.rev]
  omega

theorem Simple.reverse (ok : Simple F x y p) : Simple F x y (back p) :=
  ⟨ok.1.comp Fin.rev_involutive.injective,fun i => ok.2 i.rev⟩

theorem Simple.nodup (ok : Simple F x y p) : (List.ofFn p).Nodup :=
  List.nodup_ofFn.mpr ok.1

theorem Simple.omit_start (ok : Simple F x y p) : x ∉ List.ofFn p := by
  intro mem
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp mem
  exact (ok.2 i).2.1 eq

theorem Simple.omit_frozen (ok : Simple F x y p) {a : E} (ha : a ∈ F) :
    a ∉ List.ofFn p := by
  intro mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact (ok.2 i).1 ha

variable [DecidableEq E]

def rotate (x : E) : List E → Equiv.Perm E
  | [] => Equiv.refl _
  | z :: q => (Equiv.swap x z).trans (rotate x q)

theorem rotate_fix (x : E) (q : List E) {a : E} (ne : a ≠ x) (out : a ∉ q) :
    rotate x q a = a := by
  induction q with
  | nil => rfl
  | cons z q ih =>
    rw [rotate,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ne
      (fun e => out (List.mem_cons.mpr (Or.inl e)))]
    exact ih (fun h => out (List.mem_cons.mpr (Or.inr h)))

theorem rotate_head (x z : E) (q : List E) (ne : z ≠ x) (out : z ∉ q) :
    rotate x (z :: q) x = z := by
  rw [rotate,Equiv.trans_apply,Equiv.swap_apply_left,rotate_fix x q ne out]

theorem rotate_append (x : E) (q r : List E) :
    rotate x (q ++ r) = (rotate x q).trans (rotate x r) := by
  induction q with
  | nil => rfl
  | cons z q ih => rw [List.cons_append,rotate,ih,rotate,Equiv.trans_assoc]

theorem rotate_reverse (x : E) (q : List E) :
    rotate x q.reverse = (rotate x q).symm := by
  induction q with
  | nil => rfl
  | cons z q ih =>
    rw [List.reverse_cons,rotate_append,ih]
    rfl

def switch (x : E) (p : Fin d → E) (M : E ≃ Y) :=
  (rotate x (List.ofFn p)).trans M

theorem switch_back (x : E) (p : Fin d → E) (M : E ≃ Y) :
    switch x (back p) (switch x p M) = M := by
  ext a
  simp [switch,ofFn_back,rotate_reverse]

theorem switch_at {p : Fin (d+1) → E} (M : E ≃ Y) (ok : Simple F x x p) :
    switch x p M x = M (p 0) := by
  have nd := ok.nodup
  rw [List.ofFn_succ,List.nodup_cons] at nd
  rw [switch,Equiv.trans_apply,List.ofFn_succ,
    rotate_head _ _ _ (ok.2 0).2.1 nd.1]

theorem switch_fixed (M : E ≃ Y) (ok : Simple F x x p) (free : x ∉ F)
    {a : E} (ha : a ∈ F) : switch x p M a = M a := by
  rw [switch,Equiv.trans_apply,rotate_fix _ _ (fun e : a = x => free (e ▸ ha)) (ok.omit_frozen ha)]

def directed (P : Matrix E Y ℝ) (M : E ≃ Y) : Matrix E E ℝ :=
  Matrix.of (fun a b => P a (M b))

/-- Weight of a directed walk is the product of its new matching edges.
In the inductive step, u is the current row and x the final target. -/
theorem product_word (P : Matrix E Y ℝ) (M : E ≃ Y)
    (x u : E) (q : List E) (nd : q.Nodup) (xo : x ∉ q) (uo : u ∉ q) :
    word (directed P M) u x q =
      ∏ a ∈ insert u q.toFinset, P a (M (rotate x q (Equiv.swap x u a))) := by
  induction q generalizing u with
  | nil => simp [word,directed,rotate]
  | cons z q ih =>
    obtain ⟨nz,nq⟩ := List.nodup_cons.mp nd
    have nx : z ≠ x := fun e => xo (List.mem_cons.mpr (Or.inl e.symm))
    have xq : x ∉ q := fun h => xo (List.mem_cons.mpr (Or.inr h))
    rw [word,prod_insert (by simpa using uo),Equiv.swap_apply_right,
      rotate_head _ _ _ nx nz,ih z nq xq nz]
    change P u (M z) * _ = P u (M z) * _
    congr 1
    rw [List.toFinset_cons]
    apply prod_congr rfl
    intro a ha
    have aa : a ∈ z :: q := List.mem_toFinset.mp (by simpa using ha)
    have nu : a ≠ u := fun e => uo (e ▸ aa)
    have ax : a ≠ x := fun e => xo (e ▸ aa)
    rw [Equiv.swap_apply_of_ne_of_ne ax nu,rotate,Equiv.trans_apply]

theorem product_cost (P : Matrix E Y ℝ) (M : E ≃ Y) (ok : Simple F x x p) :
    cost (directed P M) x x p =
      ∏ a ∈ insert x (List.ofFn p).toFinset, P a (switch x p M a) := by
  rw [cost,product_word P M x x _ ok.nodup ok.omit_start ok.omit_start,Equiv.swap_self]
  rfl

variable [Fintype E]

def matchingWeight (P : Matrix E Y ℝ) (M : E ≃ Y) := ∏ i, P i (M i)

omit [DecidableEq E] in
theorem weight_nn {P : Matrix E Y ℝ} (nn : ∀ i j, 0 ≤ P i j) (M : E ≃ Y) :
    0 ≤ matchingWeight P M := prod_nonneg (fun _ _ => nn _ _)

/-- The forward and backward counts use identical products. -/
theorem detailed_balance (P : Matrix E Y ℝ) (M : E ≃ Y) (ok : Simple F x x p) :
    matchingWeight P M * cost (directed P M) x x p =
      matchingWeight P (switch x p M) *
        cost (directed P (switch x p M)) x x (back p) := by
  let V := insert x (List.ofFn p).toFinset
  have same : (∏ a ∈ Vᶜ, P a (switch x p M a)) = ∏ a ∈ Vᶜ, P a (M a) := by
    apply prod_congr rfl
    intro a ha
    have hn := mem_compl.mp ha
    simp only [V,mem_insert,List.mem_toFinset,not_or] at hn
    rw [switch,Equiv.trans_apply,rotate_fix _ _ hn.1 hn.2]
  rw [product_cost P M ok,product_cost P _ ok.reverse,ofFn_back,List.toFinset_reverse]
  simp_rw [switch_back]
  unfold matchingWeight
  rw [← prod_compl_mul_prod V (fun a => P a (M a)),
    ← prod_compl_mul_prod V (fun a => P a (switch x p M a)),same]
  unfold V
  ring

end RotaPacking.Walk
