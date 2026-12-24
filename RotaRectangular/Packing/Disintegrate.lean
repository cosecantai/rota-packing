module

public import RotaRectangular.Packing.PairKernel

/-! The law of an unmarked row during replay is a completed matching
with a subset of active edges frozen. If the conditioning slice has
zero mass, replay uses the unconditioned matching. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local

namespace RotaPacking

namespace Law

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem exists_of_pos {P : Law A} {E : A → Prop} (pos : 0 < P.pr E) :
    ∃ x, E x := by
  by_contra! bad
  simp [pr,bad] at pos

theorem cond_identity (P : Law A) {E : A → Prop} (full : ∀ x, E x) : P.cond E = P := by
  have one : P.pr E = 1 := by simp [pr,full]
  apply Law.extensional
  intro x
  simpa [one,full] using P.cond_mul E x

theorem cond_map (P : Law A) (f : A → B) (E : B → Prop) :
    (P.map f).cond E = (P.cond (fun x => E (f x))).map f := by
  by_cases pos : 0 < P.pr (fun x => E (f x))
  · apply Law.extensional
    intro x
    rw [mass_map,← pr_singleton]
    apply mul_left_cancel₀ pos.ne'
    rw [cond_pr,← pr_map P f E,cond_pr,pr_map]
  · have eq : ¬ 0 < (P.map f).pr E := by rwa [pr_map]
    rw [cond,dite_eq_right eq,cond,dite_eq_right pos]

theorem bind_map (P : Law A) (K : A → Law B) (f : B → C) :
    (P.bind K).map f = P.bind (fun x => (K x).map f) := by
  apply Law.extensional
  intro z
  rw [mass_map,pr_bind]
  simp [bind,mass_map]

theorem map_bind (P : Law A) (f : A → B) (K : B → Law C) :
    (P.map f).bind K = P.bind (fun x => K (f x)) := by
  apply Law.extensional
  intro z
  change (P.map f).mean _ = _
  rw [mean_map]
  rfl

end Law

namespace Late

variable {n m d : ℕ} {D J : Finset (Fin m)}

abbrev Whole (D : Finset (Fin m)) (n d : ℕ) := Matching ↥D (univ : Finset (Fin n)) d

def selected (d : ℕ) (inc : J ⊆ D) : Finset (↥D ⊕ Fin d) :=
  univ.image (fun x : ↥J => Sum.inl (⟨x.val,inc x.property⟩ : ↥D))

theorem selected_size (inc : J ⊆ D) : (selected d inc).card ≤ J.card :=
  card_image_le.trans (by simp)

theorem selected_sep (inc : J ⊆ D) : Disjoint (dummy ↥D d) (selected d inc) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  simp [dummy] at hx

theorem frozen_iff (inc : J ⊆ D) (M N : Whole D n d) :
    Replay.slice (see J) (pass J) (see J (outcome D M)) (outcome D N) ↔
      Walk.Frozen (selected d inc) M N := by
  have atJ (L : Whole D n d) (x : ↥J) :
      (outcome D L).2.2 x.val =
        some (L (.inl (⟨x.val,inc x.property⟩ : ↥D))).val := by
    rw [outcome,extend_at _ (⟨x.val,inc x.property⟩ : ↥D)]
    rfl
  constructor
  · rintro ⟨_,eq⟩ u hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    have e := congrArg (fun a : Frame n m => a.2.2 x.val) eq
    simp only [see_at _ x.property,atJ,Option.some.injEq] at e
    exact Subtype.ext e
  · intro fr
    refine ⟨Or.inr rfl,?_⟩
    by_cases empty : J = ∅
    · simp [see,empty,outcome,extend]
    refine Prod.ext (by simp [see,empty]) (Prod.ext (by simp [see,empty]) ?_)
    funext j
    by_cases yes : j ∈ J
    · rw [see_at _ yes,see_at _ yes,atJ _ (⟨j,yes⟩ : ↥J),atJ _ (⟨j,yes⟩ : ↥J)]
      exact congrArg (fun y => some y.val)
        (fr _ (mem_image_of_mem _ (mem_univ (⟨j,yes⟩ : ↥J))))
    · rw [see_off _ yes,see_off _ yes]

theorem replay_matching (inc : J ⊆ D) (P : Law (Whole D n d))
    (witness : Whole D n d) (a : Frame n m) :
    ∃ F : Finset (↥D ⊕ Fin d), ∃ τ : Whole D n d, F.card ≤ J.card ∧
      Disjoint (dummy ↥D d) F ∧ 0 < P.pr (Walk.Frozen F τ) ∧
      Replay.rest (P.map (outcome D)) (see J) (pass J) a =
        (P.cond (Walk.Frozen F τ)).map (outcome D) := by
  let E (M : Whole D n d) := Replay.slice (see J) (pass J) a (outcome D M)
  rw [Replay.rest,Law.cond_map]
  by_cases pos : 0 < P.pr E
  · obtain ⟨M,h⟩ := Law.exists_of_pos pos
    have eq : E = Walk.Frozen (selected d inc) M := by
      funext N
      unfold E
      rw [← h.2]
      exact propext (frozen_iff inc M N)
    exact ⟨_,M,selected_size inc,selected_sep inc,eq ▸ pos,by rw [← eq]⟩
  · refine ⟨∅,witness,by simp,disjoint_empty_right _,by simp [Walk.Frozen,Law.pr],?_⟩
    rw [Law.cond_identity _ (E:=Walk.Frozen ∅ witness) (by simp [Walk.Frozen])]
    change (P.cond E).map _ = _
    rw [Law.cond,dite_eq_right pos]

end Late
end RotaPacking
