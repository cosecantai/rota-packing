module

public import RotaRectangular.Packing.TreeCount
public import Mathlib.Data.Finset.Sum

/-! Inclusion-minimal failures of Hall give connected bipartite witnesses
with exactly one fewer right vertex than left vertices. -/

@[expose] public section
noncomputable section
open Finset Sum

namespace RotaPacking.Bipartite

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype X]
  {G H : X → Finset Y} {S : Finset X} {x : X} {y : Y}

def adj (G : X → Finset Y) : X ⊕ Y → Finset (X ⊕ Y)
  | inl x => (G x).map Function.Embedding.inr
  | inr y => (univ.filter fun x => y ∈ G x).map Function.Embedding.inl

omit [DecidableEq X] in
@[simp] theorem adj_left : inr y ∈ adj G (inl x) ↔ y ∈ G x := by simp [adj]
omit [DecidableEq X] in
@[simp] theorem adj_right : inl x ∈ adj G (inr y) ↔ y ∈ G x := by simp [adj]
omit [DecidableEq X] in
@[simp] theorem no_left {u : X} : inl u ∉ adj G (inl x) := by simp [adj]
omit [DecidableEq X] in
@[simp] theorem no_right {v : Y} : inr v ∉ adj G (inr y) := by simp [adj]

omit [DecidableEq X] in
theorem adj_mono (sub : ∀ x, H x ⊆ G x) (u : X ⊕ Y) :
    adj H u ⊆ adj G u := by
  intro v h
  cases u <;> cases v <;> simp at h ⊢ <;> exact sub _ h

omit [DecidableEq X] in
theorem adj_bound {D : ℕ} (left : ∀ x, (G x).card ≤ D)
    (right : ∀ y, (univ.filter fun x => y ∈ G x).card ≤ D) (v : X ⊕ Y) :
    (adj G v).card ≤ D := by
  cases v with
  | inl x => simpa [adj] using left x
  | inr y => simpa [adj] using right y

structure Minimal (G : X → Finset Y) (S : Finset X) : Prop where
  fail : (S.biUnion G).card < S.card
  good : ∀ U ⊂ S, U.card ≤ (U.biUnion G).card

omit [DecidableEq X] [Fintype X] in
theorem minimal_of_failure {S : Finset X} (h : (S.biUnion G).card < S.card) :
    ∃ U, Minimal G U := by
  by_cases ok : ∀ U ⊂ S, U.card ≤ (U.biUnion G).card
  · exact ⟨S,h,ok⟩
  · push Not at ok
    obtain ⟨U,hu,fail⟩ := ok
    exact minimal_of_failure fail
termination_by S.card
decreasing_by exact card_lt_card hu

namespace Minimal

omit [DecidableEq X] [Fintype X] in
theorem nonempty (h : Minimal G S) : S.Nonempty := card_pos.mp (Nat.zero_lt_of_lt h.fail)

omit [Fintype X] in
theorem deficit (h : Minimal G S) : (S.biUnion G).card + 1 = S.card := by
  obtain ⟨x,hx⟩ := h.nonempty
  have le := h.good _ (erase_ssubset hx)
  have lo : (S.erase x).biUnion G ⊆ S.biUnion G := by
    intro y hy
    obtain ⟨z,hz,e⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨z,(mem_erase.mp hz).2,e⟩
  have b := le.trans (card_le_card lo)
  rw [card_erase_of_mem hx] at b
  have := h.fail
  omega

theorem connected (h : Minimal G S) :
    Tree.Connected (adj G) (S.disjSum (S.biUnion G)) := by
  obtain ⟨x,hx⟩ := h.nonempty
  refine ⟨⟨inl x,inl_mem_disjSum.mpr hx⟩,?_⟩
  intro A sub live proper
  by_contra no
  have closed (v : X ⊕ Y) (hv : v ∈ A) (u : X ⊕ Y) (hu : u ∈ S.disjSum (S.biUnion G))
      (edge : u ∈ adj G v) : u ∈ A := by
    by_contra out
    exact no ⟨v,hv,u,mem_sdiff.mpr ⟨hu,out⟩,edge⟩
  have joint (i : X) (hi : i ∈ S) (y : Y) (e : y ∈ G i) : inl i ∈ A ↔ inr y ∈ A :=
    ⟨fun h => closed _ h _ (inr_mem_disjSum.mpr (mem_biUnion.mpr ⟨i,hi,e⟩)) (adj_left.mpr e),
      fun h => closed _ h _ (inl_mem_disjSum.mpr hi) (adj_right.mpr e)⟩
  have sides := subset_disjSum.mp sub
  have some : A.toLeft.Nonempty := by
    obtain ⟨v,hv⟩ := live
    cases v with
    | inl i => exact ⟨i,mem_toLeft.mpr hv⟩
    | inr y =>
      obtain ⟨i,hi,e⟩ := mem_biUnion.mp (inr_mem_disjSum.mp (sub hv))
      exact ⟨i,mem_toLeft.mpr ((joint _ hi _ e).mpr hv)⟩
  have ss : A.toLeft ⊂ S := by
    refine ⟨sides.1,fun all => proper (Subset.antisymm sub (disjSum_subset.mpr ⟨all,?_⟩))⟩
    intro y hy
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hy
    exact mem_toRight.mpr ((joint _ hi _ e).mp (mem_toLeft.mp (all hi)))
  have cs : S \ A.toLeft ⊂ S := by
    obtain ⟨i,hi⟩ := some
    exact ⟨sdiff_subset,fun all => (mem_sdiff.mp (all (sides.1 hi))).2 hi⟩
  have l : A.toLeft.biUnion G ⊆ A.toRight := by
    intro y hy
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hy
    exact mem_toRight.mpr ((joint _ (sides.1 hi) _ e).mp (mem_toLeft.mp hi))
  have r : (S \ A.toLeft).biUnion G ⊆ S.biUnion G \ A.toRight := by
    intro y hy
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hy
    obtain ⟨si,ne⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,si,e⟩,fun hh => ne
      (mem_toLeft.mpr ((joint _ si _ e).mpr (mem_toRight.mp hh)))⟩
  have low := (h.good _ ss).trans (card_le_card l)
  have up := (h.good _ cs).trans (card_le_card r)
  rw [card_sdiff_of_subset sides.1,card_sdiff_of_subset sides.2] at up
  have := h.fail
  have right := card_le_card sides.2
  omega

end Minimal

end RotaPacking.Bipartite
