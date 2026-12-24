module

public import RotaRectangular.Packing.Reveal
public import RotaRectangular.Packing.SupportRun

/-! The interleaved process restricted to the clock of one column.
Its observation is the completed row prefix and that cell's draws so
far, with no other current-row choices revealed. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 2048
open Finset RotaPacking.Seq RotaPacking.Main RotaPacking.Column RotaRectangular.TraceBound

namespace RotaPacking.Late

variable {n m k R u : ℕ} {p : Run n m} {d : Scheme n} {a : Log n m}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {A : Pattern n m}
  {T : Finset (Fin m)} {i : Fin n} {j : Fin m} {β : ℝ} {C : Stage n m}

abbrev Memory (d : Scheme n) (m : ℕ) := Trace d m × Action d.h m

def observe (A : Pattern n m) (d : Scheme n) (j : Fin m) (t : ℕ) (z : Trace d m) :
    Memory d m :=
  (locate (charge A d.h j) t).elim default fun v =>
    (Seq.take v.1.val z,Function.update default v.1
      (fun _ => Seq.take v.2 (snd z v.1 v.1 j)))

def poolAt (C : Stage n m) (d : Scheme n) (j : Fin m) (t : ℕ) (z : Trace d m) :=
  (locate (charge C.A d.h j) t).elim ∅ fun v => (C.temp (snd z) j t).lists v.1

theorem observed (z v : Trace d m) (hu : u < charge A d.h j i) :
    observe A d j (offset (charge A d.h j) i.val + u) v =
      observe A d j (offset (charge A d.h j) i.val + u) z ↔
    Seq.take i.val v = Seq.take i.val z ∧
      Seq.take u (snd v i i j) = Seq.take u (snd z i i j) := by
  simp only [observe,locate_at hu,Option.elim,Prod.mk.injEq]
  apply and_congr_right'
  constructor
  · intro eq
    simpa using congrArg (fun x : Action d.h m => x i j) eq
  · intro eq
    rw [eq]

theorem pool_at (z : Trace d m) (hu : u < charge C.A d.h j i) :
    poolAt C d j (C.clk d.h j i.val + u) z =
      (C.temp (snd z) j (C.clk d.h j i.val + u)).lists i := by
  simp [poolAt,Stage.clk,locate_at hu]

theorem revealed (z v : Trace d m) (hu : u < charge C.A d.h j i)
    (eq : observe C.A d j (C.clk d.h j i.val+u) v =
      observe C.A d j (C.clk d.h j i.val+u) z) :
    C.temp (snd v) j (C.clk d.h j i.val+u) = C.temp (snd z) j (C.clk d.h j i.val+u) := by
  obtain ⟨past,cell⟩ := (observed z v hu).mp eq
  refine C.temp_known hu ?_ cell
  intro o lt
  have e : v o = z o := by simpa [Seq.get] using take_iff.mp past o.val lt
  simp [snd,e]

theorem trace_rate (w : Calibrated p q P) (s : ∀ i, 0 < d.h i → CellScale p q d k β i)
    (short : T.card ≤ k) (nn : 0 ≤ β) (a : Log n m) (j : Fin m)
    (t : ℕ) (ht : t < offset (charge p.A d.h j) n) (z : Trace d m) (e : Token n) :
    (law (pairKernel p d T a)).localPr (fiber (observe p.A d j t) z)
      (fun v => Late.source p.A (snd v) j t = some e) ≤
      β * (law (pairKernel p d T a)).weight (fiber (observe p.A d j t) z) := by
  obtain ⟨i,u,hu,rfl⟩ := position ht
  obtain ⟨hole,slot⟩ := charged.mp hu
  have cap := pair_cap w (s i slot.pos) short nn hole a z
  have rate := cap.reveal (H:=observe p.A d j (offset (charge p.A d.h j) i.val + u))
    slot (fun v => observed z v hu) e.2
  refine le_trans (Law.local_mono _ ?_) rate
  intro v _
  apply bit_mono
  intro eq
  dsimp only at eq
  rw [source_at _ hu,Option.map_eq_some_iff] at eq
  obtain ⟨x,hx,rfl⟩ := eq
  exact hx

def columnRun (w : Calibrated p q P) (s : ∀ i, 0 < d.h i → CellScale p q d k β i)
    (short : T.card ≤ k) (nn : 0 ≤ β)
    (v : Valid (p.ρ j) (p.board a n j) R) :
    SupportedRun ((stage p a).rank j) (law (pairKernel p d T a)) (observe p.A d j)
      β (offset (charge p.A d.h j) n) where
  seen t z := ((stage p a).temp (snd z) j t).used
  pool := poolAt (stage p a) d j
  draw t z := Late.source p.A (snd z) j t
  start _ := rfl
  known t ht x y eq := by
    obtain ⟨i,u,hu,rfl⟩ := position ht
    have e := revealed (C:=stage p a) y x hu eq
    erw [pool_at (C:=stage p a) x hu,pool_at (C:=stage p a) y hu,e]
    exact ⟨rfl,rfl⟩
  update t _ z := by
    unfold Stage.temp
    rw [drive_step]
    dsimp only [stage]
    cases Late.source p.A (snd z) j t with
    | none => rfl
    | some e => rcases e with ⟨i,x⟩; rfl
  ind t ht z hit := by
    obtain ⟨i,u,hu,rfl⟩ := position ht
    have good := ((trace_clean hit j).legal v (offset_last hu).le).valid v
    erw [pool_at (C:=stage p a) z hu,good.basis,list_card,good.size]
  valid t ht z hit e he := by
    obtain ⟨i,u,hu,rfl⟩ := position ht
    rw [source_at _ hu,Option.map_eq_some_iff] at he
    obtain ⟨x,hx,rfl⟩ := he
    erw [pool_at (C:=stage p a) z hu]
    refine mem_list.mpr ⟨rfl,?_⟩
    exact (trace_clean hit j).legal v le_rfl _ (offset_last hu) i x
      (by erw [source_at _ hu,hx]; rfl)
  rate := trace_rate w s short nn a j

theorem column_seen (w : Calibrated p q P) (s : ∀ i, 0 < d.h i → CellScale p q d k β i)
    (short : T.card ≤ k) (nn : 0 ≤ β) (v : Valid (p.ρ j) (p.board a n j) R)
    {z : Trace d m} (hit : (law (pairKernel p d T a)).w z ≠ 0) :
    (columnRun w s short nn v).extend.seen (offset (charge p.A d.h j) n) z =
      (stage p a).props (snd z) j := by
  rw [SupportedRun.extend_seen _ _ hit]
  rfl

end RotaPacking.Late
