module

public import RotaRectangular.Packing.Frames
public import RotaRectangular.Packing.CoinChecks

/-! The actual one-step law on the common frame alphabet. Only active
columns receive entries and failure contains no entries. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking

theorem Law.of_map {Ω X : Type*} [Fintype Ω] [Fintype X] {P : Law Ω}
    {f : Ω → X} {x : X} (hit : (P.map f).w x ≠ 0) :
    ∃ a, P.w a ≠ 0 ∧ f a = x := by
  rw [P.mass_map] at hit
  by_contra no
  apply hit
  refine Eq.trans ?_ (P.mean_const 0)
  apply P.mean_congr
  exact fun a ha => bit_no (fun e => no ⟨a,ha,e⟩)

namespace Main

variable {n m l h : ℕ} {A : Pattern n m} {L : Fin m → Finset (Fin n)}
  {i : Fin n} {D : Finset (Fin m)} {B η : ℝ} {G : Finset (Fin n) → Prop}
  {r : Ready (fun j : ↥D => L j) G B η l h} {P : Law (Finset (Fin n))}
  {I : Type*}

def extend (D : Finset (Fin m)) (a : Choice ↥D (Fin n)) : Frame n m :=
  (a.1,a.2.isSome,fun j => if e : j ∈ D then a.2.map (fun f => f ⟨j,e⟩) else none)

def draw (r : Ready (fun j : ↥D => L j) G B η l h)
    (P : Law (Finset (Fin n))) := (choose r P).map (extend D)

def picks (ι : I → Fin m) (f : I → Fin n) (x : Frame n m) :=
  x.2.1 = true ∧ ∀ u, x.2.2 (ι u) = some (f u)

theorem extend_at (a : Choice ↥D (Fin n)) (j : ↥D) :
    (extend D a).2.2 j = a.2.map (fun f => f j) := by simp [extend]

theorem extend_off (a : Choice ↥D (Fin n)) (j : Fin m) (hj : j ∉ D) :
    (extend D a).2.2 j = none := by simp [extend,hj]

theorem draw_picks (r : Ready (fun j : ↥D => L j) G B η l h)
    (P : Law (Finset (Fin n))) (ι : I → ↥D) (f : I → Fin n) :
    (draw r P).pr (picks (fun u => (ι u).val) f) = (choose r P).pr (played ι f) := by
  rw [draw,Law.pr_map]
  refine Law.pr_eq _ _ _ ?_
  rintro ⟨U,a⟩ _
  cases a <;> simp [picks,extend,played,requested,assigns]

theorem draw_support {r : Ready (fun j : ↥(A i) => L j) G B η l h}
    {x : Frame n m} (hit : (draw r P).w x ≠ 0) :
    P.w x.1 ≠ 0 ∧ ((¬ G x.1 ∧ x.2.1 = false ∧ ∀ j, x.2.2 j = none) ∨
      (G x.1 ∧ Sound A L x i)) := by
  obtain ⟨⟨U,a⟩,ha,rfl⟩ := Law.of_map hit
  obtain ⟨hp,right⟩ := r.support_choice ha
  refine ⟨hp,?_⟩
  rcases right with ⟨no,e⟩|⟨ok,g,e,inj,mem⟩
  · change a = none at e
    subst a
    exact Or.inl ⟨no,rfl,fun j => by simp [extend]⟩
  · change a = some g at e
    subst a
    refine Or.inr ⟨ok,rfl,?_,?_,?_⟩
    · intro j
      by_cases y : j ∈ A i <;> simp [extend,y]
    · intro j j' x p q
      by_cases hj : j ∈ A i
      · by_cases hj' : j' ∈ A i
        · simp [extend,hj,hj'] at p q
          exact congrArg Subtype.val (inj (p.trans q.symm))
        · simp [extend,hj'] at q
      · simp [extend,hj] at p
    · intro j x p
      by_cases hj : j ∈ A i
      · simp [extend,hj] at p
        subst x
        exact mem ⟨j,hj⟩
      · simp [extend,hj] at p

theorem draw_coin (r : Ready (fun j : ↥D => L j) G B η l h)
    (P : Law (Finset (Fin n))) (F : Finset (Fin n) → Prop) :
    (draw r P).pr (fun x => F x.1) = P.pr F := by
  rw [draw,Law.pr_map]
  exact r.test_probability P F

theorem draw_fail (r : Ready (fun j : ↥D => L j) G B η l h)
    (P : Law (Finset (Fin n))) :
    (draw r P).pr (fun x => x.2.1 = false) = P.pr (fun U => ¬ G U) := by
  rw [draw,Law.pr_map,← r.test_probability P]
  apply Law.pr_eq
  intro a ha
  rcases (r.support_choice ha).2 with ⟨bad,e⟩ | ⟨ok,g,e,-⟩
  · simp [extend,e,bad]
  · simp [extend,e,ok]

theorem draw_hit (r : Ready (fun j : ↥D => L j) G B η l h)
    (P : Law (Finset (Fin n))) (j : ↥D) (x : Fin n) :
    (draw r P).pr (fun a => a.2.2 j = some x) =
      (choose r P).pr (played (fun _ : Unit => j) (fun _ => x)) := by
  rw [draw,Law.pr_map]
  apply Law.pr_eq
  rintro ⟨U,a⟩ _
  rw [extend_at]
  cases a <;> simp [played,requested,assigns]

end Main
end RotaPacking
