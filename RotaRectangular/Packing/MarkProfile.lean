module

public import RotaRectangular.Packing.HallProfile

/-! Early-row marking, multiplicity and guard counts. The marker
multiplier is chosen once, independently of the order. -/

@[expose] public section
noncomputable section
open Finset RotaPacking.Main RotaPacking.Late

namespace RotaPacking.Design

namespace Size

variable {n : ℕ} (s : Size n)
include s

theorem base_low : s.z ≤ a^2*s.z := le_mul_of_one_le_left s.zp.le (one_le_pow₀ a_one)
theorem base_pos : 0 < a^2*s.z := s.zp.trans_le s.base_low

theorem freq_low : 16*(a^2*s.z) ≤ s.freq := Nat.le_ceil _

theorem freq_high : (s.freq:ℝ) ≤ 17*(a^2*s.z) := by
  unfold freq
  linarith [s.base_low,s.big,Nat.ceil_lt_add_one (by linarith [s.base_pos] : 0 ≤ 16*(a^2*s.z))]

theorem μ_big : 10^24*s.z ≤ s.μ := by
  rw [s.μ_def,F]
  linarith [s.base_low,s.zp]

theorem copies_high : 1000000000*(s.copies:ℝ) ≤ s.μ := by
  unfold copies
  linarith [Nat.floor_le (div_pos s.μp (by norm_num : (0:ℝ)<1000000000)).le]

theorem copies_low : s.μ ≤ 2000000000*(s.copies:ℝ) := by
  unfold copies
  linarith [Nat.lt_floor_add_one (s.μ/1000000000),s.μ_big,s.big]

theorem pay : 8*(s.freq:ℝ)*s.μ ≤ s.copies*(s.copies:ℝ) := by
  have h : 8*(s.freq:ℝ)*2000000000^2 ≤ s.μ := by
    rw [s.μ_def,F]
    linarith [s.freq_high,s.base_pos]
  linarith [mul_le_mul_of_nonneg_right h s.μp.le,pow_le_pow_left₀ s.μp.le s.copies_low 2]

theorem funds : Funds n s.copies s.freq s.μ s.z := by
  refine ⟨s.n2,by linarith [s.μ_big,s.big],?_,?_,s.pay,?_⟩
  · linarith [s.copies_low,s.μ_big,s.big]
  · linarith [s.copies_high,s.μp]
  · have w := s.copies_low
    rw [s.μ_def,F] at w
    exact_mod_cast (show 8*(s.freq:ℝ) ≤ s.copies by linarith [s.freq_high,s.base_pos])

end Size

namespace Scene

variable {n : ℕ} {s : Size n} (w : Scene s) {i : Fin n}

theorem markScale (j : Fin s.m) :
    MarkScale s.u s.μ (degree w.A n j) s.copies (w.cut j) := by
  have h := mul_le_mul_of_nonneg_right (w.heights.low j) s.up.le
  have h' := mul_le_mul_of_nonneg_right (w.heights.high j) s.up.le
  have e : s.μ = s.u*s.r := rfl
  refine ⟨⟨s.up.le,by linarith [s.u_tiny]⟩,by linarith [s.μ_big,s.big],s.copies_high,
    by linarith [s.μp],by linarith [s.μp],?_,?_⟩
  · unfold cut;omega
  · have le : (degree w.A n j:ℝ) ≤ 2*((w.cut j:ℝ)+1) := by
      exact_mod_cast (show degree w.A n j ≤ 2*(w.cut j+1) by unfold cut;omega)
    linarith [mul_le_mul_of_nonneg_right le s.up.le,s.μp]

theorem columnScale (j : Fin s.m) :
    ColumnScale w.A s.q w.d s.I j s.u s.μ s.β s.copies (w.cut j) := by
  have b := w.budget j
  unfold Size.B at b
  refine ⟨fun _ hi => s.q_early hi,w.markScale j,s.β_pos.le,?_,?_⟩
  · rw [Size.β,← mul_div_assoc,div_le_iff₀ s.rp]
    linarith [s.rp]
  · have h : 4 * (offset (charge w.A w.d.h j) n:ℝ) ≤ degree w.A n j :=
      by linarith [w.heights.low j,s.rp]
    exact_mod_cast h

theorem frequency (ρ : Ranks n s.m) (hi : i ∈ s.I) :
    loadCeiling (w.run ρ) s.r i ≤ s.freq := by
  change 1001/1000*s.r*(Main.density w.A i +
    Main.deviation c0 s.z (s.b n) (Main.density w.A i)) ≤ _
  rw [s.b_end]
  have h := w.deviation_end i
  unfold precision at h
  have high : Main.density w.A i + Main.deviation c0 s.z s.r (Main.density w.A i) ≤
      7*s.r/n := by
    rw [show 7*s.r/n = 7/3 * (3*s.r/n) by ring]
    linarith [(w.size i).2,s.early_high hi,w.pos i]
  refine le_trans ?_ s.freq_low
  rw [← s.ratio]
  calc
    _ ≤ 1001/1000*s.r*(7*s.r/n) :=
      mul_le_mul_of_nonneg_left high (by linarith [s.rp])
    _ ≤ _ := by
      have := s.np
      field_simp
      nlinarith

end Scene
end RotaPacking.Design
