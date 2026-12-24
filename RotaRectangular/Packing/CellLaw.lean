module

public import RotaRectangular.Packing.LiftSample
public import RotaRectangular.Packing.Disintegrate

/-! The one-cell law on an unmarked row, with a conditioning event
specified by a possibly empty set of active columns. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Main.Local RotaPacking.Walk
open RotaPacking.Seq RotaRectangular.TraceBound

namespace RotaPacking

def Cap {Y : Type*} [Fintype Y] [DecidableEq Y] {h : ℕ}
    (P : Law (Path h (Option Y))) (β : ℝ) :=
  ∀ t < h, ∀ a y, P.localPr (fiber (Seq.take t) a) (fun b => Seq.get b t = some y)
    ≤ β * P.weight (fiber (Seq.take t) a)

namespace Late

variable {n m d l h H : ℕ} {D J : Finset (Fin m)} {G : Finset (Fin n) → Prop}
  {L : Fin m → Finset (Fin n)} {B η w β : ℝ} {P : Law (Finset (Fin n))}

def cell (hw : 0 < w) (h : ℕ) (K : Law (Frame n m)) (S : Finset (Fin n)) :=
  K.bind (fun b => Padded.sample (h:=h) hw (S ∩ free b))

theorem free_partners (S : Finset (Fin n)) (M : Whole D n d) :
    (S ∩ free (outcome D M)).map (allIn (Fin n)) =
      S.map (allIn (Fin n)) ∩ Walk.partners (dummy ↥D d) M := by
  ext y
  change allIn (Fin n) y.val ∈ _ ↔ allIn (Fin n) y.val ∈ _
  rw [mem_map',mem_inter,mem_inter,mem_map',outcome,free_extend,unused_iff M y]
  rfl

theorem lift_cell (hw : 0 < w) (S : Finset (Fin n)) (s : Stochastic (full
    (fun j : ↥D => L j) univ d)) (F : Finset (↥D ⊕ Fin d)) (τ : Whole D n d) :
    (cell hw h (((matching s).cond (Walk.Frozen F τ)).map (outcome D)) S).map Padded.liftPath =
      Padded.cell hw s (dummy ↥D d) F τ (S.map (allIn (Fin n))) := by
  rw [cell,Law.map_bind,Law.bind_map,Padded.cell]
  simp_rw [Padded.sample_up,free_partners]

theorem dummy_mass (D : Finset (Fin m)) (L : Fin m → Finset (Fin n)) (y : Fin n)
    (dp : 0 < d) :
    ∑ x ∈ dummy ↥D d, full (fun j : ↥D => L j) univ d x (allIn (Fin n) y) =
      1 - ∑ j : ↥D, weights (fun j : ↥D => L j) j y := by
  simpa [target] using target_full (fun j : ↥D => L j) {y} dp

theorem unmarked_cell (hw : 0 < w) (inc : J ⊆ D)
    (r : Main.Ready (fun j : ↥D => L j) G B η l H)
    (ok : G univ) (marks : Marks P id (fun _ => 1) univ)
    (order : D.card < n) (short : (h:ℝ) * ((H:ℝ)+2) ≤ w) (size : J.card+h ≤ l)
    (load : ∀ y, 9*(1-∑ j : ↥D, weights (fun j : ↥D => L j) j y) / w ≤ β)
    (a : Frame n m) (S : Finset (Fin n)) :
    Cap (cell hw h (Replay.rest (Main.draw r P) (see J) (pass J) a) S) β := by
  let d := padding ↥D (univ : Finset (Fin n))
  have dp : 0 < d := by simpa [padding,d] using Nat.sub_pos_of_lt order
  have reg := r.regular univ ok
  let Q := matching reg.toStochastic
  have eq : Main.draw (D:=D) (L:=L) r P = Q.map (outcome D) := by
    apply Law.extensional
    intro x
    rw [← Law.pr_singleton,unmarked r ok marks]
    exact (Q.mass_map _ _).symm
  rw [eq]
  obtain ⟨M,_⟩ := reg.toStochastic.positive
  obtain ⟨F,τ,le,sep,pos,id⟩ := replay_matching inc Q M a
  rw [id]
  intro t ht b y
  refine Padded.lift_rate (lift_cell hw S reg.toStochastic F τ) b y β ?_
  refine (Padded.proposal_cap reg (r.band univ ok) hw short (by omega : F.card+h ≤ l) sep
    τ _ pos ht _ (allIn _ y)).trans ?_
  rw [dummy_mass D L y dp]
  exact mul_le_mul_of_nonneg_right (load y) (Law.weight_nn _ _)

end Late
end RotaPacking
