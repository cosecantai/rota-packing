module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# A Sperner parity argument, without a triangulation library

A cochain assigns a bit to each finite vertex set, including the empty face.
We evaluate cochains on a subdivided simplex by recursively coning over the
subdivided facets. This avoids constructing an ambient triangulation and
identifying its interior faces. Cancellation is encoded by `boundary_boundary`.
-/

@[expose] public section
noncomputable section
open Finset
namespace RotaRectangular.Subdivision

abbrev Bit := ZMod 2
abbrev Cochain (V : Type*) := Finset V → Bit

variable {V : Type*} [DecidableEq V]
private theorem cancel (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

def boundary (f : Cochain V) (s : Finset V) : Bit := ∑ v ∈ s, f (s.erase v)

def cone (a : V) (f : Cochain V) (s : Finset V) : Bit :=
  if a ∈ s then 0 else f (insert a s)

theorem boundary_boundary (f : Cochain V) (s : Finset V) :
    boundary (boundary f) s = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [boundary]
  | insert a s ha ih =>
    unfold boundary at *
    rw [sum_insert ha, erase_insert ha]
    have aux (x : V) (hx : x ∈ s) :
        (∑ v ∈ (insert a s).erase x, f (((insert a s).erase x).erase v)) =
        f (s.erase x) + ∑ v ∈ s.erase x, f (insert a ((s.erase x).erase v)) := by
      have hax : a ≠ x := by rintro rfl; contradiction
      have h : a ∉ s.erase x := fun h => ha (mem_erase.mp h).2
      rw [erase_insert_of_ne hax, sum_insert h, erase_insert h]
      congr 1
      exact sum_congr rfl fun v hv => by
        rw [erase_insert_of_ne (show a ≠ v by rintro rfl; contradiction)]
    rw [sum_congr rfl aux, sum_add_distrib, ih (fun t => f (insert a t)), add_zero, cancel]

theorem cone_boundary (a : V) (f : Cochain V) :
    cone a (boundary f) + boundary (cone a f) = f := by
  funext s
  simp only [Pi.add_apply, cone, boundary]
  by_cases ha : a ∈ s
  · rw [ite_eq_left ha, zero_add, sum_eq_single_of_mem a ha]
    · simp [insert_erase ha]
    · intro y _ hy
      simp [mem_erase, ha, Ne.symm hy]
  · rw [ite_eq_right ha, sum_insert ha, erase_insert ha, add_assoc]
    have aux (x : V) (hx : x ∈ s) :
        f ((insert a s).erase x) =
          if a ∈ s.erase x then 0 else f (insert a (s.erase x)) := by
      have hxa : x ≠ a := by rintro rfl; contradiction
      simp [erase_insert_of_ne hxa.symm, mem_erase, ha]
    rw [sum_congr rfl aux, cancel, add_zero]

variable (b : Finset V → V)

/-- One barycentric subdivision, with the vertex count as recursion parameter. -/
def subdivide : ℕ → Cochain V → Cochain V
  | 0, f, _ => f ∅
  | m+1, f, s => ∑ x ∈ s, subdivide m (cone (b s) f) (s.erase x)

theorem subdivide_add (m : ℕ) (f g : Cochain V) :
    subdivide b m (f + g) = subdivide b m f + subdivide b m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    funext s
    have e : cone (b s) (f + g) = cone (b s) f + cone (b s) g := by
      funext t
      simp [cone]
      split <;> simp
    simp only [subdivide, e, ih, Pi.add_apply, sum_add_distrib]

theorem subdivide_boundary (m : ℕ) (f : Cochain V) :
    subdivide b (m+1) (boundary f) = boundary (subdivide b m f) := by
  induction m generalizing f with
  | zero =>
    funext s
    simp [subdivide, cone, boundary]
  | succ m ih =>
    funext s
    rw [subdivide, boundary]
    have key := congrArg (subdivide b (m+1)) (cone_boundary (b s) f)
    rw [subdivide_add, ih] at key
    rw [← key]
    simp only [Pi.add_apply, sum_add_distrib]
    rw [show (∑ x ∈ s, boundary (subdivide b m (cone (b s) f)) (s.erase x)) = 0
        from boundary_boundary _ _, add_zero]

/-- Evaluate on the result of n successive subdivisions. -/
def repeatSub : ℕ → ℕ → Cochain V → Cochain V
  | 0, _, f => f
  | n+1, m, f => subdivide b m (repeatSub n m f)

theorem repeatSub_boundary (n m : ℕ) (f : Cochain V) :
    repeatSub b n (m+1) (boundary f) = boundary (repeatSub b n m f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatSub, repeatSub, ih, subdivide_boundary]


/-- Recursively cone over a subdivided facet, keeping nondegenerate faces. -/
inductive Child : Finset V → Finset V → Prop
  | empty : Child ∅ ∅
  | step {s t : Finset V} {x : V} (hx : x ∈ s) (prev : Child (s.erase x) t)
      (fresh : b s ∉ t) : Child s (insert (b s) t)

theorem Child.card {s t : Finset V} (h : Child b s t) : t.card = s.card := by
  induction h with
  | empty => rfl
  | @step s t x hx _ fresh ih =>
    rw [card_insert_of_notMem fresh, ih, card_erase_add_one hx]

theorem distinguish {f g : Cochain V} {m : ℕ} {s : Finset V}
    (hs : s.card = m) (h : subdivide b m f s ≠ subdivide b m g s) :
    ∃ t, Child b s t ∧ f t ≠ g t := by
  induction m generalizing s f g with
  | zero =>
    obtain rfl := card_eq_zero.mp hs
    exact ⟨∅, .empty, h⟩
  | succ m ih =>
    rw [subdivide, subdivide] at h
    have h' : ∃ x ∈ s, subdivide b m (cone (b s) f) (s.erase x) ≠
        subdivide b m (cone (b s) g) (s.erase x) := by
      by_contra! hh
      exact h (sum_congr rfl hh)
    obtain ⟨x,hx,hx'⟩ := h'
    obtain ⟨t,ht,ht'⟩ := ih (by rw [card_erase_of_mem hx, hs, Nat.add_sub_cancel]) hx'
    by_cases hb : b s ∈ t
    · simp [cone, hb] at ht'
    · exact ⟨_, .step hx ht hb, by simpa [cone,hb] using ht'⟩

theorem repeatSub_zero (n m : ℕ) : repeatSub b n m 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatSub, ih]
    have h := subdivide_add b m 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem repeatSub_congr (n : ℕ) {m : ℕ} {s : Finset V} {P : Finset V → Prop}
    {f g : Cochain V} (hs : s.card = m) (hP : P s)
    (stable : ∀ s t, Child b s t → P s → P t)
    (hfg : ∀ t, t.card = m → P t → f t = g t) :
    repeatSub b n m f s = repeatSub b n m g s := by
  induction n generalizing s with
  | zero => exact hfg s hs hP
  | succ n ih =>
    rw [repeatSub, repeatSub]
    by_contra h
    obtain ⟨t,ht,ht'⟩ := distinguish b hs h
    exact ht' (ih (ht.card.trans hs) (stable _ _ ht hP))

variable {A : Type*} [DecidableEq A]

def rainbow (c : V → A) (T : Finset A) : Cochain V :=
  fun s => if s.image c = T then 1 else 0

/-- An injection onto T contributes one facet colored by T minus a fixed label.
A single repeated color gives two such facets, which cancel modulo two. -/
theorem rainbow_boundary {T : Finset A} {a : A} (ha : a ∈ T)
    {c : V → A} {s : Finset V} (hs : s.card = T.card) (hc : ∀ x ∈ s, c x ∈ T) :
    boundary (rainbow c (T.erase a)) s = rainbow c T s := by
  by_cases hh : ∃ v ∈ s, (s.erase v).image c = T.erase a
  · obtain ⟨v,hvs,hdel⟩ := hh
    let t := s.erase v
    have hv : v ∉ t := notMem_erase _ _
    have ht : t.image c = T.erase a := hdel
    have heq : s = insert v t := (insert_erase hvs).symm
    rw [heq] at hc hs ⊢
    rw [boundary, sum_insert hv, erase_insert hv]
    have hc' : c v ∈ T := hc _ (mem_insert_self ..)
    rw [card_insert_of_notMem hv] at hs
    have htcard : (t.image c).card = t.card := by
      rw [ht, card_erase_of_mem ha, ← hs, Nat.add_sub_cancel]
    have hi := card_image_iff.mp htcard
    have step (x : V) (hx : x ∈ t) :
        rainbow c (T.erase a) ((insert v t).erase x) = if c v = c x then 1 else 0 := by
      have hvx : v ≠ x := by rintro rfl; contradiction
      have hmiss : c x ∉ (t.erase x).image c := by
        intro h
        obtain ⟨y,hy,hyx⟩ := mem_image.mp h
        exact (mem_erase.mp hy).1 (hi (mem_erase.mp hy).2 hx hyx)
      rw [erase_insert_of_ne hvx, rainbow, image_insert, ← ht]
      by_cases hc : c v = c x
      · rw [hc, ← image_insert, insert_erase hx, ite_eq_left rfl, ite_eq_left rfl]
      · have hne : insert (c v) ((t.erase x).image c) ≠ t.image c :=
          fun he => by
            have hh := mem_image_of_mem c hx
            rw [← he] at hh
            exact (mem_insert.mp hh).elim (Ne.symm hc) hmiss
        rw [ite_eq_right hne, ite_eq_right hc]
    rw [sum_congr rfl step, rainbow, ite_eq_left ht, rainbow, image_insert, ht]
    by_cases hca : c v = a
    · rw [hca, insert_erase ha, ite_eq_left rfl]
      have aux (x : V) (hx : x ∈ t) : a ≠ c x := by
        have hh := mem_image_of_mem c hx
        rw [ht] at hh
        exact Ne.symm (mem_erase.mp hh).1
      rw [sum_eq_zero (fun x hx => ite_eq_right (aux x hx)), add_zero]
    · have hmem : c v ∈ t.image c := by rw [ht]; exact mem_erase.mpr ⟨hca,hc'⟩
      obtain ⟨x,hx,hx'⟩ := mem_image.mp hmem
      rw [sum_eq_single_of_mem x hx, ite_eq_left hx'.symm, cancel]
      · have hne : insert (c v) (T.erase a) ≠ T := by
          intro he; have : a ∈ insert (c v) (T.erase a) := he.symm ▸ ha
          simp [Ne.symm hca] at this
        rw [ite_eq_right hne]
      · intro y hy hyx
        exact ite_eq_right (fun he => hyx (hi hy hx (he.symm.trans hx'.symm)))
  · rw [boundary, sum_eq_zero, rainbow, ite_eq_right]
    · intro heq
      have hi : Set.InjOn c ↑s := card_image_iff.mp (by rw [heq,hs])
      obtain ⟨v,hv,hva⟩ := mem_image.mp (show a ∈ s.image c by rw [heq]; exact ha)
      refine hh ⟨v,hv,?_⟩
      ext b
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
        refine ⟨fun hh => hx (hi hx' hv (hh.trans hva.symm)),?_⟩
        rw [← heq]
        exact mem_image_of_mem c hx'
      · rintro ⟨hne,hb⟩
        rw [← heq] at hb
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
        exact ⟨x,⟨fun he => hne (he ▸ hva),hx⟩,rfl⟩
    · intro x hx
      exact ite_eq_right (fun he => hh ⟨x,hx,he⟩)

theorem Child.forall_mem {s t : Finset V} (h : Child b s t) {p : V → Prop}
    (closed : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, p x) → p (b S))
    (hs : ∀ x ∈ s, p x) : ∀ x ∈ t, p x := by
  induction h with
  | empty => simp
  | @step s t x hx _ _ ih =>
    refine (forall_mem_insert _ _ p).mpr ⟨closed s ⟨x,hx⟩ hs, ih ?_⟩
    exact fun y hy => hs y (mem_erase.mp hy).2

/-- Sperner's lemma with a general averaging operation and a face condition.
The parity is one in every original face, for any number of subdivisions. -/
theorem parity (v : A → V) (hv : Function.Injective v) (c : V → A)
    (face : Finset A → V → Prop)
    (vertex : ∀ T a, a ∈ T → face T (v a))
    (closed : ∀ T S, S.Nonempty → (∀ x ∈ S, face T x) → face T (b S))
    (color : ∀ T x, face T x → c x ∈ T)
    (n : ℕ) (T : Finset A) :
    repeatSub b n T.card (rainbow c T) (T.image v) = 1 := by
  have congrFace (U : Finset A) (m : ℕ) (hm : U.card = m) (f g : Cochain V)
      (hfg : ∀ s : Finset V, s.card = m → (∀ x ∈ s, face U x) → f s = g s) :
      repeatSub b n m f (U.image v) = repeatSub b n m g (U.image v) := by
    refine repeatSub_congr b n (P := fun s => ∀ x ∈ s, face U x)
      (by rw [card_image_of_injective _ hv,hm]) ?_ ?_ hfg
    · exact forall_mem_image.mpr (vertex U)
    · exact fun _ _ h => Child.forall_mem b h (p := face U) (closed U)
  induction T using Finset.induction_on with
  | empty =>
    simp only [card_empty, image_empty]
    clear congrFace
    induction n with
    | zero => simp [repeatSub, rainbow]
    | succ n ih => exact ih
  | insert a T ha ih =>
    have eq := congrFace (insert a T) (T.card+1) (card_insert_of_notMem ha)
      (rainbow c (insert a T)) (boundary (rainbow c T)) (by
        intro s hs hs'
        have h := rainbow_boundary (mem_insert_self a T)
          (hs.trans (card_insert_of_notMem ha).symm) (fun x hx => color _ x (hs' x hx))
        rw [erase_insert ha] at h
        exact h.symm)
    rw [card_insert_of_notMem ha, eq, repeatSub_boundary, boundary, image_insert]
    have hnot : v a ∉ T.image v := by simpa [hv.eq_iff] using ha
    rw [sum_insert hnot, erase_insert hnot, ih, add_eq_left]
    refine sum_eq_zero ?_
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    let U := (insert a T).erase i
    have hu : U.card = T.card := by
      have hi' : i ∈ insert a T := mem_insert_of_mem hi
      simp [U,card_erase_of_mem hi',card_insert_of_notMem ha]
    have hm : U.image v = (insert (v a) (T.image v)).erase (v i) := by
      rw [← image_insert]
      exact image_erase hv _ _
    rw [← hm, congrFace U T.card hu (rainbow c T) 0, repeatSub_zero]
    · rfl
    · intro s _ hs
      apply ite_eq_right
      intro he
      obtain ⟨x,hx,hxi⟩ := mem_image.mp (show i ∈ s.image c by rw [he]; exact hi)
      exact (mem_erase.mp (color U x (hs x hx))).1 hxi

end RotaRectangular.Subdivision
