module

public import RotaRectangular.Packing.Transport

/-! A second finite process depending only on the prefix through the
current action may be sampled after the first process, or interleaved
with it one action at a time. -/

@[expose] public section
noncomputable section
open Finset

namespace RotaPacking.Seq

variable {n t : ℕ} {A B : Type*} [Inhabited A] [Inhabited B]

def zip (p : Path n A × Path n B) : Path n (A × B) := fun i => (p.1 i,p.2 i)
def fst (p : Path n (A × B)) : Path n A := fun i => (p i).1
def snd (p : Path n (A × B)) : Path n B := fun i => (p i).2

omit [Inhabited A] [Inhabited B] in
theorem zip_inj : Function.Injective (zip (n:=n) (A:=A) (B:=B)) := by
  intro p q h
  exact Prod.ext (congrArg fst h) (congrArg snd h)

omit [Inhabited A] [Inhabited B] in
@[simp] theorem zip_split (p : Path n (A × B)) : zip (fst p,snd p) = p := rfl

@[simp] theorem fst_take (p : Path n (A × B)) (t : ℕ) : fst (take t p) = take t (fst p) := by
  funext i
  simp [fst,take]
  split <;> rfl

@[simp] theorem snd_take (p : Path n (A × B)) (t : ℕ) : snd (take t p) = take t (snd p) := by
  funext i
  simp [snd,take]
  split <;> rfl

@[simp] theorem fst_get (p : Path n (A × B)) (t : ℕ) : (get p t).1 = get (fst p) t := by
  unfold get fst
  split <;> rfl

@[simp] theorem snd_get (p : Path n (A × B)) (t : ℕ) : (get p t).2 = get (snd p) t := by
  unfold get snd
  split <;> rfl

variable [Fintype A] [Fintype B]

def combine (K : Kernel n A) (J : Path n A → Kernel n B) : Kernel n (A × B) :=
  fun t p => (K t (fst p)).joint (fun x => J (put (fst p) t x) t (snd p))

def causal (J : Path n A → Kernel n B) :=
  ∀ t < n, ∀ a b, take (t+1) a = take (t+1) b → J a t = J b t

def streamLaw (F : Fin n → Law A) : Kernel n A :=
  fun t _ => if h : t < n then F ⟨t,h⟩ else Law.point default

@[simp] theorem stream_at (F : Fin n → Law A) (i : Fin n) (a : Path n A) :
    streamLaw F i.val a = F i := by simp [streamLaw]

variable [DecidableEq A] [DecidableEq B]

theorem stream_result (F : Fin n → Law A) :
    law (streamLaw F) = Law.independent (X:=fun _ : Fin n => A) F := by
  apply Law.extensional
  intro a
  change prob (streamLaw F) n a = ∏ i, (F i).w (a i)
  rw [prob,← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ => by simp [get]

theorem interleave (K : Kernel n A) (J : Path n A → Kernel n B) (h : causal J) :
    ((law K).joint (fun a => law (J a))).map zip = law (combine K J) := by
  apply Law.extensional
  intro p
  rw [← zip_split p,Law.mass_inj _ zip_inj]
  change prob K n (fst p) * prob (J (fst p)) n (snd p) = prob (combine K J) n p
  rw [prob,prob,prob,← prod_mul_distrib]
  refine prod_congr rfl fun t ht => ?_
  have lt := mem_range.mp ht
  have eq : take (t+1) (put (take t (fst p)) t (get (fst p) t)) = take (t+1) (fst p) := by
    apply Eq.symm
    rw [take_next lt]
    refine ⟨?_,rfl⟩
    exact take_iff.mpr fun s hs => by simp [get_take,hs]
  simp only [combine,Law.joint,fst_take,snd_take,fst_get,snd_get,h t lt _ _ eq]

theorem simultaneous (K : Kernel n A) (L : Kernel n B) :
    ((law K).joint (fun _ => law L)).map zip = law (combine K (fun _ => L)) :=
  interleave K (fun _ => L) (by intro _ _ _ _ _; rfl)

end RotaPacking.Seq
