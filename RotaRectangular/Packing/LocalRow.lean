module

public import RotaRectangular.Packing.Projection

/-! The projected row law and its relative error. When all selected
columns are holes, the ratio is exactly one, even for rejected coin
outcomes. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.LocalDraw

namespace RotaPacking.Main.Local

variable {n m : ℕ} {D : Finset (Fin m)} {L : ↥D → Finset (Fin n)}
  {P : Law (Finset (Fin n))} {Q : Law (Frame n m)} {b e δ : ℝ}

def localRow (L : ↥D → Finset (Fin n)) (P : Law (Finset (Fin n))) : Law (Frame n m) := by
  classical
  exact if D = ∅ then P.map (blank m) else
    if u : ∀ j, (L j).Nonempty then (tuple u).map (code D) else Law.point default

theorem empty_row (h : D = ∅) (L : ↥D → Finset (Fin n)) (P : Law (Finset (Fin n))) :
    localRow L P = P.map (blank m) := by simp [localRow,h]

theorem ordinary (ne : D ≠ ∅) (u : ∀ j, (L j).Nonempty) (P : Law (Finset (Fin n))) :
    localRow L P = (tuple u).map (code D) := by
  classical
  rw [localRow,ite_eq_right ne,dite_eq_left u]

theorem exceptional_close (empty : D = ∅)
    (coins : ∀ F : Finset (Fin n) → Prop, Q.pr (fun x => F x.1) = P.pr F)
    (x : Frame n m) :
    Replay.ratio Q (localRow L P) (see D) (pass D) x = 1 := by
  rw [empty_row empty,Replay.ratio]
  split
  · rfl
  · next h =>
    have eq : Q.pr (Replay.slice (see D) (pass D) x) = (P.map (blank m)).w x := by
      rw [Law.mass_map,← coins]
      exact Q.pr_eq _ _ fun a _ => by simp [Replay.slice,see,pass,empty]
    rw [eq,div_self h]

theorem ordinary_close (ne : D ≠ ∅) (u : ∀ j, (L j).Nonempty)
    (nn : 0 ≤ b) (inv : ∀ j, ((L j).card:ℝ)⁻¹ ≤ b)
    (cheap : Law.collisionCost ↥D b ≤ 1/2)
    (en : 0 ≤ e) (bound : e + Law.collisionCost ↥D b ≤ δ)
    (test : ∀ f, feasible L f →
      |Q.pr (picks Subtype.val f) - nominal L| ≤ e*nominal L) (x : Frame n m) :
    |Replay.ratio Q (localRow L P) (see D) (pass D) x - 1| ≤ δ := by
  have cn : 0 ≤ Law.collisionCost ↥D b := by unfold Law.collisionCost; positivity
  apply Replay.ratio_close (by linarith)
  intro r hr
  rw [ordinary ne u P] at hr ⊢
  obtain ⟨f,hf,rfl⟩ := Law.of_map hr
  rw [Law.mass_inj _ (code_inj D)]
  have ok := LocalDraw.support nn inv cheap hf
  have size := feasible_mass u ok
  have up := tuple_mass_lower u ok
  have lo := mul_le_mul_of_nonneg_right (lower u nn inv) ((tuple u).nn f)
  rw [size] at lo
  have h := abs_le.mp (test f ok)
  rw [Q.pr_eq _ _ (fun a _ => slice_iff ne f a),abs_le]
  constructor <;> linarith [h.1,h.2,mul_le_mul_of_nonneg_left up en,
    mul_nonneg cn ((tuple u).nn f),mul_le_mul_of_nonneg_right bound ((tuple u).nn f)]

theorem projection_support {A : Pattern n m} {F : Fin m → Finset (Fin n)}
    {i : Fin n} {a : Frame n m} (h : Sound A F a i)
    (sub : D ⊆ A i) (e : ∀ j : ↥D, L j = F j.val)
    (live : ∀ j, (L j).Nonempty) (coins : P.w a.1 ≠ 0) :
    (localRow L P).w (see D a) ≠ 0 := by
  by_cases empty : D = ∅
  · rw [empty_row empty,see,ite_eq_left empty,Law.mass_inj _ blank_inj]
    exact coins
  choose f hf using fun j : ↥D =>
    Option.isSome_iff_exists.mp ((h.full j.val).mpr (sub j.property))
  have ok : feasible L f := by
    constructor
    · intro j k eq
      exact Subtype.ext (h.inj j.val k.val (f k) (eq ▸ hf j) (hf k))
    · intro j
      rw [e j]
      exact (mem_inter.mp (h.source _ _ (hf j))).1
  rw [ordinary empty live,(see_eq empty _ f).mpr hf,Law.mass_inj _ (code_inj D)]
  exact ((nominal_pos live).trans_le (tuple_mass_lower live ok)).ne'

theorem local_support {A : Pattern n m} {F : Fin m → Finset (Fin n)}
    {i : Fin n} {a : Frame n m}
    {L' : ↥(A i) → Finset (Fin n)}
    (e : ∀ j : ↥(A i), L' j = F j.val) (live : ∀ j, (L' j).Nonempty)
    (nn : 0 ≤ b) (inv : ∀ j, ((L' j).card:ℝ)⁻¹ ≤ b)
    (cheap : Law.collisionCost ↥(A i) b ≤ 1/2)
    (hit : (localRow L' P).w a ≠ 0) : Sound A F a i := by
  by_cases empty : A i = ∅
  · rw [empty_row empty] at hit
    obtain ⟨U,_,rfl⟩ := Law.of_map hit
    exact ⟨rfl,fun j => by simp [blank,empty],by simp [blank],by simp [blank]⟩
  rw [ordinary empty live] at hit
  obtain ⟨f,hf,rfl⟩ := Law.of_map hit
  have ok := LocalDraw.support nn inv cheap hf
  refine ⟨rfl,?_,?_,?_⟩
  · intro j
    by_cases hj : j ∈ A i <;> simp [code,extend,hj]
  · intro j k x hj hk
    by_cases a : j ∈ A i
    · by_cases c : k ∈ A i
      · simp [code,extend,a,c] at hj hk
        exact congrArg Subtype.val (ok.1 (hj.trans hk.symm))
      · simp [code,extend,c] at hk
    · simp [code,extend,a] at hj
  · intro j x hx
    by_cases a : j ∈ A i
    · simp [code,extend,a] at hx
      subst x
      have inside := ok.2 ⟨j,a⟩
      rw [e] at inside
      exact mem_inter.mpr ⟨inside,mem_univ _⟩
    · simp [code,extend,a] at hx

end RotaPacking.Main.Local
