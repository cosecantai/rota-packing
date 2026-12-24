module

public import RotaRectangular.Packing.EarlySafety
public import RotaRectangular.Packing.Finish
public import RotaRectangular.Packing.RowHall

/-! A successful trace with Hall in the sampled late rows and the
proved early safety conditions produces a good occurrence-level plan. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Column

namespace RotaPacking.Late

variable {n m c k₀ : ℕ} {p : Run n m} {a : Log n m} {I : Finset (Fin n)}
  {i : Fin n} {j l : Fin m} {h : Fin n → ℕ} {z : Book h m} {μ : ℝ} {cut : Fin m → ℕ}
  {P : Fin n → Law (Finset (Fin n))} {q : Fin n → ℝ} {C : Stage n m} {d : Scheme n}

def coversRow (A : Pattern n m) (z : Book h m) (i : Fin n) :=
  Bipartite.Hall (Bipartite.picked (read A h i (z i)))

theorem actual_holes (A : Pattern n m) (out : i ∉ I) :
    holes (late A I) i = holesAt A i := by
  ext j
  simp [holes,out]

theorem skip_holes (A : Pattern n m) (inside : i ∈ I) :
    holes (late A I) i = ∅ := by
  ext j
  simp [holes,inside]

theorem hall (good : ∀ i ∉ I, coversRow C.A z i) : LateHall (late C.A I) (C.props z) := by
  intro i
  by_cases inside : i ∈ I
  · rw [skip_holes _ inside]
    intro S
    have no : S = ∅ := eq_empty_of_forall_notMem (fun j _ => notMem_empty _ j.property)
    simp [no]
  rw [actual_holes _ inside]
  intro S
  refine (good i inside S).trans ?_
  rw [← card_map (f:=Column.row i)]
  apply card_le_card
  intro e he
  obtain ⟨y,hy,rfl⟩ := mem_map.mp he
  obtain ⟨x,hx,hit⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨Stage.mem_props.mpr ⟨x.property,hit⟩,rfl⟩⟩

theorem disjoint_proposals (ok : p.Success a)
    (cl : (stage p a).clean z (usable p a) l) :
    Disjoint (p.board a n j).used ((stage p a).props z l) := by
  apply disjoint_left.mpr
  rintro ⟨i,x⟩ hj hl
  have free := cl.free hl
  rw [usable_success ok,mem_free] at free
  exact free j ((Main.used ..).mp hj).2

theorem disjoint_marks (ok : p.Success a) :
    Disjoint (p.board a n j).used (allTokens (markedBases p I a) l) := by
  apply disjoint_left.mpr
  rintro ⟨i,x⟩ hj hl
  exact (mem_marked_bases.mp hl).2.2 (ok.played.allowed hj)

theorem plan (w : Calibrated p q P) (fund : Funds n k₀ c μ p.z)
    (v : Book d.h m) (hit : ((stage p a).post d (usable p a)).w v ≠ 0)
    (safe : Safe p I k₀ c cut μ a v) (good : ∀ i ∉ I, coversRow p.A v i) :
    ∃ π : Plan n m, π.Good p.ρ := by
  obtain ⟨count,g,bounds⟩ := (safe.ready w fund).guards
  let π : Plan n m :=
    ⟨early p.A I,late p.A I,fun j => (p.board a n j).used,(stage p a).props v,
      markedBases p I a,ground p.A I,cut,k₀,c,1/100,count,g⟩
  have eq : π.holesCount = degree p.A n := by
    funext j
    exact (degree_holes p.A I j).symm
  have cl := Stage.post_clean hit
  have valid := safe.main.played.valid w.rows
  refine ⟨π,separate p.A I,?_,fun j => (valid j).used,fun _ _ ne => safe.main.played.fresh ne,
    fun _ l => disjoint_proposals safe.main (cl l),fun _ _ => disjoint_marks safe.main,
    fun j => (cl j).independent (valid j),hall (C:=stage p a) good,?_,?_⟩
  · intro j
    change Covers _ (late p.A I j ∪ early p.A I j)ᶜ
    rw [active_eq]
    exact safe.main.played.covers j
  · intro j i e he
    exact (mem_list.mp (mem_inter.mp he).1).1
  · rw [eq]
    exact bounds

end RotaPacking.Late
