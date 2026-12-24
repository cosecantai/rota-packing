module
public import RotaRectangular.Packing.Covering
public import RotaRectangular.Packing.BalanceSwap
public import Mathlib.Data.Fintype.Sigma

/-! A deterministic placement theorem using the weighted swap estimate.
Keep one surviving basis in every row of every column. The potential
charges a token exponentially in the number of columns that lost it. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaPacking.Covering
variable {E : Type} [DecidableEq E] {n m d L : ℕ}
  {B : Fin n → Finset E} {D : Fin m → Fin n → Finset E}
  {r : Fin m → Finset E → ℕ}

abbrev Item (B : Fin n → Finset E) := Σ i, ↥(B i)

def loss (D : Fin m → Fin n → Finset E) (z : Item B) : ℕ :=
  ∑ j, if z.2.val ∈ D j z.1 then 0 else 1

def weight (D : Fin m → Fin n → Finset E) (z : Item B) : ℕ := 2 ^ loss D z

structure Live (B : Fin n → Finset E) (D : Fin m → Fin n → Finset E)
    (r : Fin m → Finset E → ℕ) (d L : ℕ) : Prop where
  size : ∀ i, (B i).card = m
  law : ∀ j, RankLaw (r j)
  top : ∀ j U, r j U ≤ d
  sub : ∀ j i, D j i ⊆ B i
  card : ∀ j i, (D j i).card = d
  rank : ∀ j i, r j (D j i) = d
  budget : (∑ z : Item B, weight D z) ≤ 2^L

theorem Live.right (h : Live B D r d L) (room : 4*L ≤ m) (z : Item B) :
    3*m ≤ 4*(univ.filter fun j => z.2.val ∈ D j z.1).card := by
  have le : 2^loss D z ≤ (2:ℕ)^L :=
    (single_le_sum (f := weight D) (fun _ _ => Nat.zero_le _) (mem_univ z)).trans h.budget
  have bound : loss D z ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  have eq : loss D z + (univ.filter fun j => z.2.val ∈ D j z.1).card = m := by
    rw [loss,card_filter,← sum_add_distrib]
    have one (j : Fin m) :
        (if z.2.val ∈ D j z.1 then 0 else 1) + (if z.2.val ∈ D j z.1 then 1 else 0) = 1 := by
      split <;> simp
    simp [one]
  omega

theorem Live.partners (h : Live B D r d L) (a : Fin n) (j : Fin m) (i : Fin n) :
    ∃ p : ↥(B a) → E, Set.InjOn p {x | x.val ∈ D j a} ∧
      ∀ x : ↥(B a), x.val ∈ D j a →
      (D j i |>.erase (p x)).card = d-1 ∧
      residual (r j) {x.val} ((D j i).erase (p x)) = d-1 ∧
      ∀ U, residual (r j) {x.val} U ≤ d-1 := by
  obtain ⟨f,hf⟩ := live_step (h.law j) ((h.rank j a).trans (h.card j a).symm)
    ((h.rank j i).trans (h.card j i).symm) ((h.card j a).trans (h.card j i).symm)
    (fun U => (h.top j U).trans_eq (h.card j i).symm)
  let p (x : ↥(B a)) := if hx : x.val ∈ D j a then (f ⟨x.val,hx⟩).val else x.val
  refine ⟨p,?_,?_⟩
  · intro x hx y hy e
    change x.val ∈ D j a at hx
    change y.val ∈ D j a at hy
    simp only [p,dite_eq_left hx,dite_eq_left hy] at e
    exact Subtype.ext (congrArg (fun u : ↥(D j a) => u.val) (f.injective (Subtype.ext e)))
  · intro x hx
    simpa only [p,dite_eq_left hx,h.card] using (hf ⟨x.val,hx⟩).2

theorem Live.step (h : Live B D r d L) (a : Fin n) (pos : 0 < m)
    (wide : 3*m ≤ 4*d) (room : 4*L ≤ m) :
    ∃ (f : Fin m ≃ ↥(B a)) (D' : Fin m → Fin n → Finset E),
      Live B D' (fun j => residual (r j) {(f j).val}) (d-1) (L+57) ∧
      ∀ j, r j {(f j).val} = 1 := by
  choose p inj prop using fun j i => h.partners a j i
  let A (j : Fin m) := univ.filter (fun y : ↥(B a) => y.val ∈ D j a)
  let C (y : ↥(B a)) := univ.filter fun j => y.val ∈ D j a
  let q (z : Item B) (j : Fin m) (y : ↥(B a)) : ℕ :=
    if y.val ∈ D j a ∧ p j z.1 y = z.2.val then 1 else 0
  have unit (z : Item B) (j : Fin m) : ∑ y, q z j y ≤ 1 := by
    unfold q
    rw [← card_filter]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨ax,bx⟩ := (mem_filter.mp hx).2
    obtain ⟨ay,by'⟩ := (mem_filter.mp hy).2
    exact inj j z.1 ax ay (bx.trans by'.symm)
  have left (j : Fin m) : 3 * Fintype.card (Fin m) ≤ 4 * (A j).card := by
    have eq : (A j).image Subtype.val = D j a := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hy).2
      · intro hx
        exact mem_image.mpr ⟨⟨x,h.sub j a hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    rw [Fintype.card_fin,← card_image_of_injective _ Subtype.val_injective,eq,h.card]
    exact wide
  obtain ⟨f,ok,cost⟩ := BalanceSwap.balanced (fun z : Item B => weight D z) q A C
    (by simp [A,C]) (by simp [h.size]) (by simpa using pos) left
    (fun y => by rw [Fintype.card_fin]; exact h.right room ⟨a,y⟩) unit
  have mem (j : Fin m) : (f j).val ∈ D j a := (mem_filter.mp (ok j)).2
  let D' (j : Fin m) (i : Fin n) := (D j i).erase (p j i (f j))
  have live j i := prop j i (f j) (mem j)
  refine ⟨f,D',⟨h.size,fun j => residual_law (h.law j) _,fun j => (live j a).2.2,
    fun j i => (erase_subset _ _).trans (h.sub j i),fun j i => (live j i).1,
    fun j i => (live j i).2.1,?_⟩,?_⟩
  · apply le_trans _ (cost.trans ((Nat.mul_le_mul_left _ h.budget).trans_eq
      (by rw [mul_comm,pow_add])))
    apply sum_le_sum
    intro z _
    change 2^loss D' z ≤ 2^loss D z * 2^BalanceSwap.hits (q z) f
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold loss BalanceSwap.hits
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases eq : p j z.1 (f j) = z.2.val
    · simp [q,mem,eq,D']
    · simp [q,mem,eq,D',Ne.symm eq]
  · intro j
    exact (indep_subset (h.law j) ((h.rank j a).trans (h.card j a).symm)
      (singleton_subset_iff.mpr (mem j))).trans (card_singleton _)

theorem Live.place (T : Finset (Fin n)) (h : Live B D r d L)
    (pos : 0 < m) (wide : 3*m + 4*T.card ≤ 4*d)
    (room : 4*(L+57*T.card) ≤ m) :
    ∃ g : Fin n → Fin m → E, (∀ i ∈ T, univ.image (g i) = B i) ∧
      ∀ j, r j (T.image fun i => g i j) = T.card := by
  induction T using Finset.induction_on generalizing D r d L with
  | empty =>
    have ex (i) : (B i).Nonempty := card_pos.mp ((h.size i).symm ▸ pos)
    exact ⟨fun i _ => (ex i).choose, by simp, fun j => by simp [rank_empty (h.law j)]⟩
  | @insert a T ha ih =>
    rw [card_insert_of_notMem ha] at wide room ⊢
    obtain ⟨f,D',next,one⟩ := h.step a pos (by omega) (by omega)
    obtain ⟨g,rows,rank⟩ := ih next (by omega) (by omega)
    let G := Function.update g a (fun j => (f j).val)
    have same (i) (hi : i ∈ T) : G i = g i :=
      Function.update_of_ne (show i ≠ a from fun eq => ha (eq ▸ hi)) _ _
    refine ⟨G,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hin
      · ext x
        simp only [G,Function.update_self,mem_image,mem_univ,true_and]
        exact ⟨fun ⟨j,e⟩ => e ▸ (f j).property,
          fun hx => ⟨f.symm ⟨x,hx⟩,by simp⟩⟩
      rw [same i hin,rows i hin]
    · intro j
      have eq : T.image (fun i => G i j) = T.image (fun i => g i j) :=
        image_congr fun i hi => by rw [same i hi]
      have step := residual_eq (h.law j) {(f j).val} (T.image fun i => g i j)
      rw [one,rank j,singleton_union] at step
      rw [image_insert,eq,show G a j = (f j).val by simp [G],step.symm]

theorem truncLaw {μ : Finset E → ℕ} (law : RankLaw μ) (m : ℕ) :
    RankLaw (fun S => min (μ S) m) := by
  refine ⟨fun S => (min_le_left _ _).trans (law.bound S),
    fun _ _ sub => min_le_min (law.mono sub) le_rfl,?_⟩
  intro S T
  have := law.sub S T
  have := law.mono (show S ∩ T ⊆ S from inter_subset_left)
  have := law.mono (show S ∩ T ⊆ T from inter_subset_right)
  omega

theorem budgetBound (m : ℕ) (large : 128 ≤ m) : m ≤ 2^(m/16) := by
  have aux (l : ℕ) (hl : 8 ≤ l) : 16*(l+1) ≤ 2^l := by
    induction l,hl using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have := aux (m/16) (by omega)
  omega

/-- A finite deterministic bound for prescribed rows, allowing different
matroids for the output columns and arbitrary overlaps between rows. -/
theorem linearPlacement (pos : 0 < m) (wide : 456*n ≤ m) : Placement n m := by
  intro E _ B r size law rank
  by_cases hn : n = 0
  · subst n
    exact ⟨Fin.elim0,by simp, fun j => by simp [rank_empty (law j)]⟩
  let R (j : Fin m) (S : Finset E) := min (r j S) m
  let D (_ : Fin m) := B
  have init : Live B D R m (m/16+m/16) := by
    refine ⟨size,fun j => truncLaw (law j) m,fun _ _ => min_le_right _ _,
      fun _ _ => Subset.rfl,fun _ => size,fun j i => by simp [R,D,rank],?_⟩
    have one (z : Item B) : weight D z = 1 := by simp [weight,loss,D,z.2.property]
    have b := budgetBound m (by omega)
    rw [pow_add]
    simp only [one,sum_const,card_univ,Nat.nsmul_eq_mul,mul_one,Item,
      Fintype.card_sigma,Fintype.card_coe,size,Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) b
  obtain ⟨g,rows,cols⟩ := init.place univ pos (by simp; omega) (by simp; omega)
  refine ⟨g,fun i => rows i (mem_univ _),fun j => ?_⟩
  have eq := cols j
  rw [card_univ,Fintype.card_fin] at eq
  have ub := ((law j).bound (univ.image fun i => g i j)).trans card_image_le
  rw [card_univ,Fintype.card_fin] at ub
  exact le_antisymm ub (eq.symm.trans_le (min_le_left _ _))

/-- The corresponding covering, with all prescribed columns used. -/
theorem linearCover (hn : 0 < n) (wide : 456*n ≤ m)
    {α : Type*} (M : Fin m → Matroid α) (B : Fin n → Set α)
    (rank : ∀ j, (M j).eRank = n) (rows : ∀ j i, (M j).IsBase (B i)) :
    ∃ g : Fin n → Fin m → α, (∀ i, Set.range (g i) = B i) ∧
      ∀ j, Function.Injective (fun i => g i j) ∧
        (M j).IsBase (Set.range fun i => g i j) :=
  ofPlacement (linearPlacement (by omega) wide) hn (by omega) M B rank rows

end RotaPacking.Covering
