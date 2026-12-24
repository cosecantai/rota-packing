module

public import RotaRectangular.Packing.FrameLaw

/-! A compact statement of the input probabilities for one main-stage
update. The marginal uses the relative estimate, and the joint upper
bound may be used through the entire clipping order. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Main

variable {n m l h : ℕ} {A : Pattern n m} {L : Fin m → Finset (Fin n)}
  {i : Fin n} {b η δ ε γ q k : ℝ}
  {P : Law (Finset (Fin n))}

structure Rate (A : Pattern n m) (L : Fin m → Finset (Fin n)) (i : Fin n)
    (Q : Law (Frame n m)) (b δ ε : ℝ) (l : ℕ) : Prop where
  scale : 4 ≤ b
  fail_nn : 0 ≤ δ
  err_nn : 0 ≤ ε
  support : ∀ a, Q.w a ≠ 0 →
    (a.2.1 = false ∧ ∀ j, a.2.2 j = none) ∨ Sound A L a i
  stopped : Q.pr (fun a => a.2.1 = false) ≤ δ
  single : ∀ j ∈ A i, ∀ x ∈ L j,
    |Q.pr (fun a => a.2.2 j = some x) - ((L j).card:ℝ)⁻¹| ≤ ε * ((L j).card:ℝ)⁻¹
  joint : ∀ {I : Type} [Fintype I] (ι : I → Fin m), Function.Injective ι →
    (∀ u, ι u ∈ A i) → ∀ f : I → Fin n, Fintype.card I ≤ l+1 →
    Q.pr (fun a => ∀ u, a.2.2 (ι u) = some (f u)) ≤ (20/b)^(Fintype.card I)

theorem rate (bal : Balanced (fun j : ↥(A i) => L j) q k (10/b) γ)
    (r : Ready (fun j : ↥(A i) => L j)
      (Pass (fun j : ↥(A i) => L j) q k) (10/b) η l h)
    (marks : Marks P id (fun _ => q) univ)
    (hb : 4 ≤ b) (bad : P.pr (fun U => ¬ Pass (fun j : ↥(A i) => L j) q k U) ≤ δ)
    (cost : totalError 1 (10/b/2) δ (2*(4*η+3*(10/b))) ≤ ε) (ne : 0 ≤ ε) :
    Rate A L i (draw r P) b δ ε l := by
  refine ⟨hb,(P.pr_nn _).trans bad,ne,?_,by rw [draw_fail]; exact bad,?_,?_⟩
  · intro a ha
    exact (draw_support ha).2.imp And.right And.right
  · intro j hj x hx
    let j' : ↥(A i) := ⟨j,hj⟩
    let ι (_ : Unit) := j'
    let f (_ : Unit) := x
    have sz (y : ↥(A i)) : (Fintype.card Unit:ℝ)^2 ≤ (L y).card := by
      simpa using (show (1:ℝ) ≤ (L y).card by exact_mod_cast card_pos.mpr (bal.live y))
    have a := r.choice_error marks (by linarith [bal.low]) bal.up bal.live sz bal.short
      (by simp; linarith [bal.low]) (fun _ ok =>
        bal.small_errors ok ι (by simpa using bal.gap_le))
      bad (by simp) (by simpa using r.small)
      (show Function.Injective ι from fun _ _ _ => Subsingleton.elim ..)
      (show Function.Injective f from fun _ _ _ => Subsingleton.elim ..) (fun _ => hx)
    rw [draw_hit r P j' x]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cost (by positivity))
    simpa [LocalDraw.nominal,ι,f,j'] using a
  · intro I inst ι inj active f sz
    cases isEmpty_or_nonempty I with
    | inl none => simpa using (draw r P).pr_le_one (fun _ => True)
    | inr some =>
      let g (u : I) : ↥(A i) := ⟨ι u,active u⟩
      have ig : Function.Injective g := fun _ _ e => inj (congrArg Subtype.val e)
      have eq : (draw r P).pr (fun a => ∀ u, a.2.2 (ι u) = Option.some (f u)) =
          (draw r P).pr (picks (fun u => (g u).val) f) := by
        apply Law.pr_eq
        intro a ha
        refine ⟨fun yes => ⟨?_,yes⟩,And.right⟩
        rcases (draw_support ha).2 with ⟨-,bad⟩|⟨-,ok⟩
        · obtain ⟨u⟩ := some
          cases (bad.2 _).symm.trans (yes u)
        · exact ok.success
      rw [eq,draw_picks,show 20/b = 2*(10/b) by ring]
      exact r.choice_upper P ig f sz

end RotaPacking.Main
