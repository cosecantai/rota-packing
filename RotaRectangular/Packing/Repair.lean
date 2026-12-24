module
public import RotaRectangular.Packing.Live
public import RotaRectangular.Greedy

/-! A full circuit can be repaired or shortened in at most three moves.
All ranks are on occurrences, so no simplicity assumption is needed. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular
namespace RotaPacking.Repair

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {X Y Z : Fin n → E} {i j : Fin n} {x : E}

def col (Y : Fin n → E) := univ.image Y
def rest (Y : Fin n → E) (j : Fin n) := (univ.erase j).image Y
def put (Y : Fin n → E) (j : Fin n) (x : E) := Function.update Y j x
def Good (ρ : Finset E → ℕ) (Y : Fin n → E) := ρ (col Y) = n
structure Full (ρ : Finset E → ℕ) (X : Fin n → E) : Prop where
  bad : ρ (col X) + 1 = n
  all : ∀ i, ρ (rest X i) = ρ (col X)

omit [Fintype E] in
theorem sub (X : Fin n → E) (j) : rest X j ⊆ col X :=
  image_mono X (erase_subset _ _)

omit [Fintype E] in
theorem here (X : Fin n → E) (i) : X i ∈ col X := mem_image_of_mem _ (mem_univ _)

omit [Fintype E] in
theorem other (X : Fin n → E) (ne : i ≠ j) : X i ∈ rest X j :=
  mem_image_of_mem _ (mem_erase.mpr ⟨ne,mem_univ _⟩)

omit [Fintype E] in
theorem repr (Y : Fin n → E) (j) : col Y = insert (Y j) (rest Y j) := by
  unfold col rest
  rw [← image_insert,insert_erase (mem_univ j)]

omit [Fintype E] in
theorem same (Y : Fin n → E) (j) (x) : rest (put Y j x) j = rest Y j :=
  image_congr fun _ hi => Function.update_of_ne (mem_erase.mp hi).1 _ _

omit [Fintype E] in
theorem putCol (Y : Fin n → E) (j) (x) : col (put Y j x) = insert x (rest Y j) := by
  rw [repr _ j,same,show put Y j x j = x by simp [put]]

theorem Full.inside (h : Full ρ (put Y j x)) : x ∈ cl ρ (rest Y j) := by
  have he := h.all j
  rw [same,putCol] at he
  exact mem_cl.mpr he.symm

variable (law : RankLaw ρ)
include law

omit [Fintype E] in
theorem restSize (Y : Fin n → E) (i : Fin n) : ρ (rest Y i) < n := by
  have h := (law.bound (rest Y i)).trans card_image_le
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  have := i.isLt
  omega

theorem Full.span (h : Full ρ X) (i : Fin n) : cl ρ (col X) = cl ρ (rest X i) := by
  apply Subset.antisymm _ (cl_mono law (sub _ _))
  have inc : col X ⊆ cl ρ (rest X i) := by
    have eq := h.all i
    rw [repr X i] at eq ⊢
    exact insert_subset (mem_cl.mpr eq.symm) (cl_contains _ _)
  exact (cl_mono law inc).trans (cl_idem law _).subset

theorem Full.repaired (h : Full ρ X) (out : x ∉ cl ρ (col X)) (i : Fin n) :
    Good ρ (put X i x) := by
  rw [h.span law i] at out
  have lt := (law.mono (subset_insert x (rest X i))).lt_of_ne (Ne.symm (mt mem_cl.mpr out))
  have upper := (law.bound (col (put X i x))).trans card_image_le
  rw [card_univ,Fintype.card_fin,putCol] at upper
  unfold Good
  rw [putCol]
  have := h.bad
  have := h.all i
  omega

theorem Full.noUnique {S : Finset E} (h : Full ρ X)
    (outside : X i ∉ cl ρ S) (others : ∀ l, l ≠ i → X l ∈ cl ρ S) : False := by
  have inc : rest X i ⊆ cl ρ S := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    exact others l (mem_erase.mp hl).1
  have e := cl_contains ρ (col X) (here X i)
  rw [h.span law i] at e
  exact outside ((cl_idem law _).subset (cl_mono law inc e))

theorem Good.outside (g : Good ρ Y) (i : Fin n) : Y i ∉ cl ρ (rest Y i) := by
  intro e
  have lt := restSize law Y i
  unfold Good at g
  rw [repr Y i,mem_cl.mp e] at g
  omega

theorem Good.cross (g : Good ρ Y) (h : Full ρ (put Y j x)) (ne : i ≠ j) :
    x ∉ cl ρ (rest Y i) := by
  intro e
  apply h.noUnique law (i := i) (S := rest Y i)
  · rw [show put Y j x i = Y i from Function.update_of_ne ne _ _]
    exact g.outside law i
  intro l hl
  by_cases eq : l = j
  · simpa [put,eq] using e
  rw [show put Y j x l = Y l from Function.update_of_ne eq _ _]
  exact cl_contains _ _ (other Y hl)

def Direct (ρ : Finset E → ℕ) (X Y : Fin n → E) :=
  ∃ i, Y i ∉ cl ρ (col X) ∧ ¬ Full ρ (put Y i (X i))

def Back (ρ : Finset E → ℕ) (X Y : Fin n → E) :=
  ∃ i, Y i ∉ cl ρ (col X) ∧ Full ρ (put Y i (X i)) ∧
    Direct ρ (put Y i (X i)) (put X i (Y i))

theorem Good.escape (g : Good ρ Y) (h : Full ρ X) :
    ∃ i, Y i ∉ cl ρ (col X) := by
  by_contra! bad
  have le := law.mono (show col Y ⊆ cl ρ (col X) by
    intro x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    exact bad l)
  rw [cl_rank law] at le
  have := h.bad
  unfold Good at g
  omega

theorem criterion (h : Full ρ X) (g : Good ρ Y)
    (first : ¬ Direct ρ X Y) (back : ¬ Back ρ X Y)
    (full : Full ρ (put Y j (X j))) : Y j ∉ cl ρ (col X) := by
  intro inside
  obtain ⟨i,out⟩ := g.escape law h
  have ne : i ≠ j := fun e => out (e.symm ▸ inside)
  have f : Full ρ (put Y i (X i)) := by
    by_contra no
    exact first ⟨i,out,no⟩
  apply back
  refine ⟨i,out,f,j,?_,?_⟩
  · rw [f.span law i,same,show put X i (Y i) j = X j from Function.update_of_ne ne.symm _ _]
    exact g.cross law full ne
  intro target
  apply target.noUnique law (i := i) (S := col X)
  · simpa [put,ne] using out
  intro l hl
  by_cases eq : l = j
  · simpa [put,eq,ne.symm] using inside
  simpa [put,hl,eq] using cl_contains ρ (col X) (here X l)

theorem support (g : Good ρ Y) (top : ∀ U, ρ U ≤ n) (x : E)
    (W : Finset E) (miss : ∀ i, Y i ∉ W → x ∈ cl ρ (rest Y i)) :
    x ∈ cl ρ W := by
  classical
  let L := (col Y).powerset.filter fun S => x ∈ cl ρ S
  have base : ρ (col Y) = (col Y).card := le_antisymm (law.bound _)
    (by rw [g]; exact card_image_le.trans (by simp))
  have ne : col Y ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,mem_cl.mpr
    (le_antisymm ((top _).trans_eq g.symm) (law.mono (subset_insert _ _)))⟩
  obtain ⟨T,hT,opt⟩ := exists_min_image L Finset.card ⟨_,ne⟩
  obtain ⟨ht,hx⟩ := mem_filter.mp hT
  have subT := mem_powerset.mp ht
  refine cl_mono law (show T ⊆ W from ?_) hx
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp (subT hy)
  by_contra no
  have hit : x ∈ cl ρ (T ∩ rest Y i) := mem_cl.mpr
    (span_inter law base subT (sub Y i) (mem_cl.mp hx) (mem_cl.mp (miss i no)))
  have eq := eq_of_subset_of_card_le inter_subset_left
    (opt _ (mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans subT),hit⟩))
  exact g.outside law i (cl_contains ρ _ ((mem_inter.mp (eq.symm ▸ hy :
    Y i ∈ T ∩ rest Y i)).2))

def Via (ρ : Finset E → ℕ) (X Y Z : Fin n → E) :=
  ∃ i, Y i ∉ cl ρ (col X) ∧ Full ρ (put Y i (X i)) ∧
    (Direct ρ (put Y i (X i)) Z ∨ Back ρ (put Y i (X i)) Z)

def Stop (ρ : Finset E → ℕ) (X Y : Fin n → E) :=
  ¬ Direct ρ X Y ∧ ¬ Back ρ X Y

omit law in
theorem force (stop : Stop ρ X Y) (out : Y i ∉ cl ρ (col X)) :
    Full ρ (put Y i (X i)) := by
  by_contra bad
  exact stop.1 ⟨i,out,bad⟩

omit law in
theorem after (no : ¬ Via ρ X Y Z) (out : Y i ∉ cl ρ (col X))
    (full : Full ρ (put Y i (X i))) : Stop ρ (put Y i (X i)) Z :=
  ⟨fun e => no ⟨i,out,full,Or.inl e⟩,fun e => no ⟨i,out,full,Or.inr e⟩⟩

theorem trapped (top : ∀ U, ρ U ≤ n) (h : Full ρ X) (g : Good ρ Y)
    (gz : Good ρ Z) (sy : Stop ρ X Y) (sz : Stop ρ X Z)
    (yz : ¬ Via ρ X Y Z) (zy : ¬ Via ρ X Z Y) (out : Y j ∉ cl ρ (col X)) :
    Z j ∈ cl ρ (insert (Y j) (cl ρ (col X) ∩ cl ρ (rest Y j))) := by
  have fy := force sy out
  by_cases zin : Z j ∈ cl ρ (col X)
  · apply cl_contains
    refine mem_insert_of_mem (mem_inter.mpr ⟨zin,?_⟩)
    by_contra no
    have ext : Z j ∉ cl ρ (col (put Y j (X j))) := by rwa [fy.span law j,same]
    have f := force (after yz out fy) ext
    rw [show put Y j (X j) j = X j by simp [put]] at f
    exact criterion law h gz sz.1 sz.2 f zin
  have fz := force sz zin
  have bad : ¬Full ρ (put Z j (Y j)) := by
    intro both
    have ok := after zy zin fz
    have check : Full ρ (put Y j (put Z j (X j) j)) := by simpa [put] using fy
    have no := criterion law fz g ok.1 ok.2 check
    rw [fz.span law j,same] at no
    exact no both.inside
  apply support law g top
  intro i miss
  have ne : i ≠ j := by intro e; subst i; exact miss (mem_insert_self ..)
  have yo : Y i ∉ cl ρ (col X) :=
    fun e => miss (mem_insert_of_mem (mem_inter.mpr ⟨e,cl_contains _ _ (other Y ne)⟩))
  have fi := force sy yo
  by_contra no
  have ext : Z j ∉ cl ρ (col (put Y i (X i))) := by rwa [fi.span law i,same]
  have f := force (after yz yo fi) ext
  rw [show put Y i (X i) j = Y j from Function.update_of_ne ne.symm _ _] at f
  exact bad f

theorem doubleOutside (A : Fin n → Fin n → E) (c : Fin n) (h : Full ρ (A c))
    (rows : ∀ i, Good ρ (fun y => A y i)) :
    ∃ y, y ≠ c ∧ ∃ i j, i ≠ j ∧ A y i ∉ cl ρ (col (A c)) ∧ A y j ∉ cl ρ (col (A c)) := by
  choose f hf using fun i => (rows i).escape law h
  have ne (i) : f i ≠ c := by
    intro eq
    apply hf i
    rw [eq]
    exact cl_contains _ _ (here _ _)
  by_contra! bad
  have inj : Function.Injective f := by
    intro i j eq
    by_contra diff
    have inH := bad (f i) (ne i) i j diff (hf i)
    rw [eq] at inH
    exact hf j inH
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective inj) c
  exact ne i hi

/-- Either a single swap, a return swap, or a swap to a third
column followed by at most one return escapes the full-circuit state.
Full.repaired proves that each source column becomes a basis. -/
theorem threeMoves (top : ∀ U, ρ U ≤ n) (A : Fin n → Fin n → E)
    (c : Fin n) (h : Full ρ (A c)) (good : ∀ y, y ≠ c → Good ρ (A y))
    (rows : ∀ i, Good ρ (fun y => A y i)) :
    ∃ y, y ≠ c ∧ (Direct ρ (A c) (A y) ∨ Back ρ (A c) (A y) ∨
      ∃ z, z ≠ c ∧ z ≠ y ∧ Via ρ (A c) (A y) (A z)) := by
  by_contra no
  have stop (y) (hy : y ≠ c) : Stop ρ (A c) (A y) :=
    ⟨fun e => no ⟨y,hy,Or.inl e⟩,fun e => no ⟨y,hy,Or.inr (Or.inl e)⟩⟩
  have block (y z) (hy : y ≠ c) (hz : z ≠ c) (ne : z ≠ y) :
      ¬ Via ρ (A c) (A y) (A z) :=
    fun e => no ⟨y,hy,Or.inr (Or.inr ⟨z,hz,ne,e⟩)⟩
  obtain ⟨y,hy,i,j,ne,oi,oj⟩ := doubleOutside law A c h rows
  let H := cl ρ (col (A c))
  let K := cl ρ (rest (A y) j)
  let W := insert (A y j) (H ∩ K)
  have all : col (fun z => A z j) ⊆ cl ρ W := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    by_cases zc : z = c
    · subst z
      exact cl_contains ρ W (mem_insert_of_mem (mem_inter.mpr
        ⟨cl_contains _ _ (here _ _),(force (stop y hy) oj).inside⟩))
    by_cases zy : z = y
    · subst z; exact cl_contains ρ W (mem_insert_self ..)
    exact trapped law top h (good y hy) (good z zc) (stop y hy) (stop z zc)
      (block y z hy zc zy) (block z y zc hy (Ne.symm zy)) oj
  have lower := law.mono all
  rw [rows j,cl_rank law] at lower
  have upper : ρ W ≤ 1 + ρ (H ∩ K) := by
    have le := rank_union_le law {A y j} (H ∩ K)
    rw [singleton_union] at le
    exact le.trans (Nat.add_le_add_right ((law.bound _).trans_eq (card_singleton _)) _)
  have lt : ρ H < ρ (H ∪ K) := by
    have sub' : insert (A y i) H ⊆ H ∪ K :=
      insert_subset (mem_union_right _ (cl_contains _ _ (other _ ne))) subset_union_left
    have out : A y i ∉ cl ρ H := by unfold H; rwa [cl_idem law]
    exact lt_of_lt_of_le ((law.mono (subset_insert _ _)).lt_of_ne
      (Ne.symm (mt mem_cl.mpr out))) (law.mono sub')
  have small : ρ K < n := (cl_rank law _).trans_lt (restSize law _ _)
  have := law.sub H K
  omega

omit [Fintype E] in
/-- The last target either has full rank or rank n-1 with a dependent
proper subcolumn. The latter contains a shorter circuit. -/
theorem destination (g : Good ρ Y) (stop : ¬ Full ρ (put Y j x)) :
    Good ρ (put Y j x) ∨ (ρ (col (put Y j x)) + 1 = n ∧
      ∃ i, ρ (rest (put Y j x) i) + 1 < n) := by
  have le := rank_union_le law {Y j} (rest Y j)
  rw [singleton_union,← repr,g] at le
  have one := (law.bound {Y j}).trans_eq (card_singleton _)
  have sub' := law.mono (sub (put Y j x) j)
  rw [same] at sub'
  have upper := (law.bound (col (put Y j x))).trans card_image_le
  rw [card_univ,Fintype.card_fin] at upper
  by_cases eq : ρ (col (put Y j x)) = n
  · exact Or.inl eq
  have bad : ρ (col (put Y j x)) + 1 = n := by omega
  refine Or.inr ⟨bad,?_⟩
  by_contra! no
  exact stop ⟨bad,fun i => by have := law.mono (sub (put Y j x) i); have := no i; omega⟩

end RotaPacking.Repair
