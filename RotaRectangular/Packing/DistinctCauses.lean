module

public import RotaRectangular.Packing.Attack

/-! From actual losses with distinct labels to a reference event with
specified token survival and one designated deletion per cause row. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 2048
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking.Late

variable {n m k t : ℕ} {p : Run n m} {d : Scheme n} {o y : Fin n}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {δ : ℕ → ℝ} {r B β : ℝ}
  {f : Fin t → Fin m} {b : Log n m} {v z : Book d.h m}

def lostCol (p : Run n m) (d : Scheme n) (o y : Fin n) (x : Full d m) :=
  (stage p x.1).missing x.2 o y

def labels (p : Run n m) (d : Scheme n) (o y : Fin n) (x : Full d m) :=
  (stage p x.1).cause x.2 o y

variable (w : Calibrated p q P)
include w

theorem lost_attack (ok : p.Success b) (hit : ((stage p b).post d (usable p b)).w z ≠ 0)
    (fits : Tuples.fits (lostCol p d o y (b,z)) (labels p d o y (b,z)) ∅ f)
    (same : mask (univ.image f) v = mask (univ.image f) z) :
    attacked p d o y f (project p.A (univ.image f) b) (Seq.zip (b,v)) := by
  let T := univ.image f
  let a := project p.A T b
  let C := stage p b
  let D := stage p a
  have board : C.agrees D T := agrees ok T
  have lost (i : Fin t) : f i ∈ C.missing z o y := (fits.2 i).1
  have index (i : Fin t) : f i ∈ T := mem_image_of_mem f (mem_univ i)
  constructor
  · intro j
    by_cases hj : j ∈ T
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      have mem := (mem_sdiff.mp (mem_filter.mp (lost i)).2).1
      change onSet T {y} (f i) ⊆ (D.S (f i)).live o
      rw [onSet,ite_eq_left (index i),singleton_subset_iff,← board.2.2 _ (index i)]
      exact mem
    · rw [onSet,ite_eq_right hj]
      exact empty_subset _
  · refine ⟨labels p d o y (b,z) ∘ f,fits.1,?_⟩
    intro i
    have cl := Stage.post_clean hit (f i)
    have spec := Stage.cause_spec cl (ok.played.valid w.rows (f i)) (lost i)
    have past (l) : z l l (f i) = v l l (f i) := by
      rw [← masked z (index i),← same,masked v (index i)]
    have moved := Stage.deletes_transfer (C:=C) (D:=D) board.1 board.2.1
      (board.2.2 _ (index i)) past spec
    simp only [attack,snd_take,Seq.get,Fin.isLt,dite_true]
    exact moved

theorem distinct_prob (s : Scale p q k δ) (height : Heights p.A r) (cost : costSmall p k)
    (cells : ∀ i, 0 < d.h i → CellScale p q d k β i) (nn : 0 ≤ β)
    (budget : within p.A d B) (bp : 0 ≤ B) (few : t ≤ k) (one : 1 ≤ k)
    (o y : Fin n) (inj : Function.Injective f) :
    (outcomeLaw p d).pr (fun x => p.Success x.1 ∧
      Tuples.fits (lostCol p d o y x) (labels p d o y x) ∅ f) ≤
      2 * ((2 * (2*r/n)^t) * (B*β)^t) + Real.exp (-(p.z^3)/2) := by
  have short : (univ.image f).card ≤ k := by simpa [card_image_of_injective _ inj] using few
  refine (compare_full w s short _ (attacked p d o y f) ?_).trans ?_
  · intro b z _ hit h
    exact ⟨h.1,fun v same => lost_attack w h.1 hit h.2 same⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (local_deletions w cells nn s height cost budget bp few one o y inj) (by norm_num)) _

end RotaPacking.Late
