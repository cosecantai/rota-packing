module

public import RotaRectangular.Packing.HoleRows

/-! The early event uses one main column, its hole-row marks and
the proposals at that column. It is unchanged by restriction to that
column, independently of all other actions in either stage. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 2048
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Main.Local RotaPacking.Column
open RotaAllocation

namespace RotaPacking

theorem Marked.transfer {E I : Type*} [DecidableEq E] [Fintype E] [Fintype I]
    {ρ : Finset E → ℕ} {D Z Z' : Finset E} {L : I → Finset E} {R k cut : ℕ} {μ : ℝ}
    (h : Marked ρ D L Z R k cut μ) (eq : thin L Z = thin L Z') :
    Marked ρ D L Z' R k cut μ := by
  refine ⟨fun i => ?_,?_,fun S hs => ?_⟩
  · rw [← eq]
    exact h.lists i
  · unfold rich
    rw [← eq]
    exact h.groups
  · rw [← eq]
    exact h.sturdy S hs

namespace ProposalRun

variable {E Ω κ : Type*} [DecidableEq E] [Fintype Ω] [DecidableEq κ]
  {ρ σ : Finset E → ℕ} {P : Law Ω} {H : ℕ → Ω → κ} {β : ℝ} {T : ℕ}

def changeRank (r : ProposalRun ρ P H β T) (e : ρ = σ) : ProposalRun σ P H β T :=
  { r with ind := by rw [← e]; exact r.ind }

end ProposalRun

namespace Late

variable {n m k cut : ℕ} {p : Run n m} {a b : Log n m} {I : Finset (Fin n)}
  {j : Fin m} {h : Fin n → ℕ} {z v : Book h m} {μ : ℝ}

def column (p : Run n m) (I : Finset (Fin n)) (j : Fin m) (k cut : ℕ) (μ : ℝ)
    (a : Log n m) (z : Book h m) :=
  Marked ((stage p a).rank j) (ground p.A I j) (bases p I a j) (frameMarks a)
    (degree p.A n j) k cut μ ∧
  Stable (residual ((stage p a).rank j) ((stage p a).props z j)) (markedBases p I a j) k cut

theorem thin_agree (board : p.board a n j = p.board b n j)
    (coins : ∀ i ∈ early p.A I j, (a i).1 = (b i).1) :
    markedBases p I a j = markedBases p I b j := by
  funext i
  ext e
  simp only [markedBases,markedRows,thin,bases,mem_inter,mem_list,frameMarks,mem_marked,board]
  refine and_congr_right fun he => ?_
  rw [he.1,coins _ i.property]

theorem column_transfer (ok : column p I j k cut μ a z)
    (board : p.board a n j = p.board b n j)
    (coins : ∀ i ∈ early p.A I j, (a i).1 = (b i).1) (past : ∀ i, z i i j = v i i j) :
    column p I j k cut μ b v := by
  have eq := thin_agree board coins
  have ρ : (stage p a).rank j = (stage p b).rank j := by simp [Stage.rank,stage,board]
  have L : bases p I a j = bases p I b j := by funext i; simp [bases,board]
  have Y : (stage p a).props z j = (stage p b).props v j :=
    Stage.props_agree rfl rfl board past
  unfold column
  rw [← ρ,← L,← Y,← eq]
  refine ⟨ok.1.transfer ?_,ok.2⟩
  unfold markedBases markedRows at eq
  rw [← L] at eq
  exact eq

theorem from_local (ok : p.Success b) (same : mask {j} v = mask {j} z)
    (yes : column p I j k cut μ (project p.A {j} b) v) :
    column p I j k cut μ b z := by
  refine column_transfer yes (projected ok.played (mem_singleton_self j)) ?_ ?_
  · intro i hi
    simp [project,early_focus hi,see,blank]
  · intro i
    rw [← masked v (mem_singleton_self j),same,masked _ (mem_singleton_self j)]

theorem paint_stage (p : Run n m) (T : Finset (Fin m)) (a : Log n m) (U : Sheet n) :
    stage p (paint p.A T a U) = stage p a := by simp [stage]

theorem paint_bases (p : Run n m) (I : Finset (Fin n))
    (T : Finset (Fin m)) (a : Log n m) (U : Sheet n) :
    bases p I (paint p.A T a U) = bases p I a := by
  funext j i
  simp [bases]

end Late
end RotaPacking
