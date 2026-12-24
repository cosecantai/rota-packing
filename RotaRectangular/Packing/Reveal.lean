module

public import RotaRectangular.Packing.PairCap

/-! Lift a cell marginal bound either to adaptive targets within that
cell or to fibers of the full row process through a partial cell. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Seq RotaRectangular.TraceBound

namespace RotaPacking.Cap

variable {Y A κ : Type*} [DecidableEq Y] [Fintype Y] [Inhabited A]
  [DecidableEq A] [Fintype A] [DecidableEq κ]
  {h n t : ℕ} {β : ℝ} {Q : Law (Path h (Option Y))}

theorem target (cap : Cap Q β) (ht : t < h) (f : Path h (Option Y) → Y) :
    Q.pr (fun a => Seq.get a t = some (f (Seq.take t a))) ≤ β := by
  refine le_trans ?_ (le_of_eq (Q.mean_const β))
  apply sum_le_of_fiber (Seq.take t)
  intro a
  let S := fiber (Seq.take t) a
  let y := f (Seq.take t a)
  have eq : (∑ b ∈ S, Q.w b * bit (Seq.get b t = some (f (Seq.take t b)))) =
      Q.localPr S (fun b => Seq.get b t = some y) := by
    exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
  refine eq.trans_le ((cap t ht a y).trans_eq ?_)
  rw [← sum_mul,mul_comm]
  rfl

theorem any (cap : Cap Q β) (f : ℕ → Path h (Option Y) → Y) :
    Q.pr (fun a => ∃ t < h, Seq.get a t = some (f t (Seq.take t a))) ≤ h * β := by
  refine (Q.union_bound (range h)
    (fun t a => Seq.get a t = some (f t (Seq.take t a))) ?_).trans ?_
  · exact fun _ ⟨t,ht,e⟩ => ⟨t,mem_range.mpr ht,e⟩
  · simpa using sum_le_sum (s:=range h) (fun t ht => cap.target (mem_range.mp ht) (f t))

variable {K : Kernel n A} {g : A → Path h (Option Y)} {i : Fin n}
  {a : Path n A} {H : Path n A → κ}

omit [DecidableEq Y] [Fintype Y] in
theorem row_pr (K : Kernel n A) (i : Fin n) (a : Path n A) (B : A → Prop) :
    (law K).pr (fun b => Seq.take i.val b = Seq.take i.val a ∧ B (b i)) =
      (law K).weight (fiber (Seq.take i.val) a) * (K i.val (Seq.take i.val a)).pr B := by
  have eq := local_mean K i.isLt a (fun x => bit (B x))
  refine Eq.trans ?_ eq
  change _ = (law K).localPr _ (fun b => B (Seq.get b i.val))
  rw [Law.localPr_eq_pr]
  exact (law K).pr_eq _ _ fun b _ => by simp [fiber,Seq.get]

theorem reveal (cap : Cap ((K i.val (Seq.take i.val a)).map g) β) (ht : t < h)
    (history : ∀ b, H b = H a ↔ Seq.take i.val b = Seq.take i.val a ∧
      Seq.take t (g (b i)) = Seq.take t (g (a i))) (y : Y) :
    (law K).localPr (fiber H a) (fun b => Seq.get (g (b i)) t = some y) ≤
      β * (law K).weight (fiber H a) := by
  have step := cap t ht (g (a i)) y
  rw [Law.localPr_eq_pr,Law.weight_eq_pr,Law.pr_map,Law.pr_map] at step
  rw [Law.localPr_eq_pr,Law.weight_eq_pr]
  simp only [fiber,mem_filter,mem_univ,true_and,history,and_assoc] at step ⊢
  rw [row_pr K i a (fun x => Seq.take t (g x) = Seq.take t (g (a i)) ∧
    Seq.get (g x) t = some y),row_pr K i a (fun x => Seq.take t (g x) = Seq.take t (g (a i))),
    mul_left_comm β]
  exact mul_le_mul_of_nonneg_left step (Law.weight_nn _ _)

end RotaPacking.Cap
