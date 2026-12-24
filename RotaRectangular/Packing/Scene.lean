module

public import RotaRectangular.Packing.ProposalMeans

/-! The parameters used after selecting an active pattern. Conditioning
on that selection leaves the coin law and all proposals explicit. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design

structure Scene {n : ℕ} (s : Size n) where
  A : Pattern n s.m
  shape : Shape A s.p s.I s.prelim s.z s.r s.B

namespace Size

variable {n : ℕ} (s : Size n) {i : Fin n}

def q (i : Fin n) := if i ∈ s.I then 1-s.u else 1
def copies := ⌊s.μ / 1000000000⌋₊
def freq := ⌈16 * (a^2*s.z)⌉₊
def pair := 1000 * (a^2*s.z)

theorem q_range (i : Fin n) : 3/4 ≤ s.q i ∧ s.q i ≤ 1 := by
  unfold q
  split <;> constructor <;> linarith [s.u_tiny,s.up]

theorem q_early (hi : i ∈ s.I) : 1-s.q i = s.u := by rw [q,ite_eq_left hi];ring
theorem q_late (hi : i ∉ s.I) : s.q i = 1 := ite_eq_right hi

def P (i : Fin n) : Law (Finset (Fin n)) :=
  coins (fun _ => s.q i) fun _ => ⟨by linarith [(s.q_range i).1],(s.q_range i).2⟩

theorem marks (i : Fin n) : Marks (s.P i) id (fun _ => s.q i) univ := coins_marks _ _

theorem β_pos : 0 < s.β := div_pos (by norm_num) s.rp
theorem B_pos : 0 < s.B := div_pos s.rp (by norm_num)
theorem pair_pos : 0 < s.pair := by
  have ap : 0 < a := by linarith [a_one]
  have zp := s.zp
  unfold pair
  positivity

theorem choose : Nonempty (Scene s) := by
  obtain ⟨A,h⟩ := s.pattern
  exact ⟨A,h⟩

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s) {i : Fin n}

theorem heights : Heights w.A s.r :=
  w.shape.heights s.m_lt s.rp (by unfold Size.B; linarith [s.rp]) (fun _ hi => s.h_pos hi)

theorem size (i : Fin n) : s.p i/4 ≤ Main.density w.A i ∧ Main.density w.A i ≤ 2*s.p i :=
  w.shape.size s.m_large s.m_small (s.p_pos i).le

theorem pos (i : Fin n) : 0 < Main.density w.A i := by linarith [(w.size i).1,s.p_pos i]

theorem sub (i : Fin n) : Main.density w.A i ≤ slack w.A i := density_le s.m_small i

theorem sp (i : Fin n) : 0 < slack w.A i := (w.pos i).trans_le (w.sub i)

def d : Scheme n :=
  ⟨s.h,fun i => slack w.A i * s.r / 3,fun i => div_pos (mul_pos (w.sp i) s.rp) (by norm_num)⟩

def run (ρ : Ranks n s.m) := make w.A ρ s.b s.q s.P s.z c0 s.l

def label (i : Fin n) := Main.density w.A i*s.r/(4000*s.k)
def cut (j : Fin s.m) := degree w.A n j / 2

def params : Parameters n s.m where
  I := s.I
  d := w.d
  q := s.q
  P := s.P
  k := s.k
  δ := s.δ
  r := s.r
  μ := s.μ
  u := s.u
  β := s.β
  B := s.B
  copies := s.copies
  freq := s.freq
  cut := w.cut
  pair := s.pair
  label := w.label

theorem budget : within w.A w.d s.B := w.shape.budget

theorem coin_range (i : Fin n) :
    Main.density w.A i ≤ coinGap n (w.A i) (s.q i) ∧
    coinGap n (w.A i) (s.q i) ≤ slack w.A i := by
  have h : coinGap n (w.A i) (s.q i) = slack w.A i - (1-s.q i) := by
    unfold coinGap slack; ring
  rw [h]
  constructor
  · rw [slack_eq]
    by_cases hi : i ∈ s.I
    · rw [s.q_early hi]; linarith [s.gap_ratio.1,s.up]
    · rw [s.q_late hi]; linarith [s.gap_ratio.1,s.up]
  · linarith [(s.q_range i).2]

theorem low (i : Fin n) : K/4*s.root i.val ≤ Main.density w.A i := by
  linarith [s.p_root i,(w.size i).1]

theorem coin_low (i : Fin n) : K/4*s.root i.val ≤ coinGap n (w.A i) (s.q i) :=
  (w.low i).trans (w.coin_range i).1

theorem slack_small (i : Fin n) : slack w.A i ≤ 1/s.x^28 := by
  have xp := s.xp
  have q : 1/s.x^61 ≤ 1/s.x^30 :=
    one_div_le_one_div_of_le (by positivity) (s.pow (by decide))
  rw [slack_eq]
  calc
    _ ≤ 7*(1/s.x^30) := by
      linarith [s.gap_ratio.2,(s.u_high.trans q),(w.size i).2,s.p_high i]
    _ ≤ _ := by
      have h : 7 ≤ s.x^2 := by linarith [s.xpow (j:=2) (by decide),s.big,s.compare]
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h (pow_nonneg xp.le 28)]

end Scene
end RotaPacking.Design
