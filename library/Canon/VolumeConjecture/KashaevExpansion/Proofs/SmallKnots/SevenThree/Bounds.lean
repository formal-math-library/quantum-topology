import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Saddle

/-!
# The bounds at the saddle of the reduced sum of `7₃`

The box certificate passes its tests on the lines and on the form; the core is the whole region, a
box cut by `b - c - d ≥ 46/256`.  The real value is a sum of functions of one variable each, so
outside the region it is bounded by tests in one variable, the multiplier `2025000` of the cut
separating the variables.

## Main results

* `VolumeConjecture.Expansion.SevenThree.saddleBounds`
-/

noncomputable section

open Set

namespace VolumeConjecture.Expansion.SevenThree

open GridTable

/-- The boxes, the height, the level and the bound of the form. -/
def certificate : BoxCertificate 4 where
  region := [(7, 98), (176, 241), (7, 98), (7, 98)]
  argRegion := [(176, 241), (7, 98), (7, 98), (7, 98), (70, 240), (46, 250)]
  core := [(7, 98), (176, 241), (7, 98), (7, 98)]
  saddleRe := [(18623, 18624), (108233, 108234), (20852, 20853), (14166, 14167)]
  saddleIm := [(-4746, -4726), (-26799, -26779), (66180, 66200), (-146594, -146574)]
  height := 94372
  level := 778900000
  formLower := 10737418
  pieces := 3
  fuel := 32

/-- The boxes of the certificate hold the saddle. -/
theorem certificate_holdsSaddle : certificate.holdsSaddle saddleData = true := by decide +kernel

/-! ### The real value outside the region -/

/-- The affine bounds on the unit steps keep `c Λ (π t / 256) / π + l t` at most `K` on
`[p, p + w]`. -/
def lineBelow (c l K : ℤ) (p w : ℕ) : Bool :=
  decide (0 < w ∧ p + w ≤ 256) && (List.range w).all fun i =>
    (lobLine c (p + i) (p + i + 1)).any fun gm =>
      decide (gm.1 + (gm.2 + l) * (p + i) ≤ K) && decide (gm.1 + (gm.2 + l) * (p + i + 1) ≤ K)

/-- The bound given by a passed test of one variable. -/
theorem lobFun_add_le {c l K : ℤ} {p w : ℕ} (h : lineBelow c l K p w = true) {t : ℝ}
    (h1 : (p : ℝ) ≤ t) (h2 : t ≤ (p : ℝ) + w) : lobFun c t + l * t ≤ K := by
  simp only [lineBelow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Option.any_eq_true_iff_get] at h
  obtain ⟨⟨hw, hpw⟩, h⟩ := h
  obtain ⟨i, hi, ha, hb⟩ : ∃ i < w, ((p + i : ℕ) : ℝ) ≤ t ∧ t ≤ ((p + i + 1 : ℕ) : ℝ) := by
    have hf := Nat.floor_le (sub_nonneg.2 h1)
    have hl := Nat.lt_floor_add_one (t - p)
    rcases lt_or_ge ⌊t - p⌋₊ w with hlt | hge
    · exact ⟨_, hlt, by push_cast; linarith, by push_cast; linarith⟩
    · obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
      have hge' : ((k + 1 : ℕ) : ℝ) ≤ (⌊t - p⌋₊ : ℝ) := Nat.cast_le.2 hge
      push_cast at hge' h2
      exact ⟨k, k.lt_succ_self, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨hs, hlo, hhi⟩ := h i hi
  have hline := lobLine_spec (Option.some_get hs).symm (by omega) ha hb
  set gm := (lobLine c (p + i) (p + i + 1)).get hs
  have hlo' := (Int.cast_le (R := ℝ)).2 hlo
  have hhi' := (Int.cast_le (R := ℝ)).2 hhi
  push_cast at hlo' hhi' ha hb
  rcases le_total 0 ((gm.2 : ℝ) + l) with hm | hm
  · nlinarith [mul_le_mul_of_nonneg_left hb hm]
  · nlinarith [mul_le_mul_of_nonpos_left ha hm]

/-- The tests of one variable: the maximum of each function, its bound beside the region, and
its bound with the multiplier of the cut. -/
theorem lineBelow_check :
    lineBelow 1 0 173500000 0 256 = true ∧ lineBelow (-2) 0 346950000 0 256 = true ∧
      lineBelow 1 0 84900000 0 7 = true ∧ lineBelow 1 0 84900000 98 158 = true ∧
      lineBelow (-2) 0 258300000 0 176 = true ∧ lineBelow (-2) 0 258300000 241 15 = true ∧
      lineBelow 1 2025000 289800000 7 91 = true ∧
      lineBelow (-2) (-2025000) (-72050000) 176 65 = true := by
  decide +kernel

/-- Outside the region the real value is below the level. -/
theorem realValue_lt {x : Fin 4 → ℝ} (hbox : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (hK : x ∉ interior (certificate.regionSet sumData)) :
    sumData.realValue x < (certificate.level : ℝ) / (unit : ℕ) := by
  obtain ⟨hA, hB, hA₀, hA₁, hB₀, hB₁, hF, hG⟩ := lineBelow_check
  have hsum : sumData.realValue x * (unit : ℕ) = lobFun 1 (x 0 * 256) + lobFun (-2) (x 1 * 256) +
      lobFun 1 (x 2 * 256) + lobFun 1 (x 3 * 256) := by
    have e : ∀ t : ℝ, Real.pi * (t * 256) / 256 = Real.pi * t := fun t => by ring
    show (-∑ j : Fin 6, _) * _ = _
    simp [sumData, DilogTerm.realArg, lobFun, Fin.sum_univ_six, Fin.sum_univ_four, e]
    ring
  have h256 : ∀ i, 0 ≤ x i * 256 ∧ x i * 256 ≤ 256 := fun i =>
    ⟨by linarith [(hbox i).1], by linarith [(hbox i).2]⟩
  have bA : ∀ i, lobFun 1 (x i * 256) ≤ 173500000 := fun i => by
    simpa using lobFun_add_le hA (t := x i * 256) (by simpa using (h256 i).1)
      (by push_cast; linarith [(h256 i).2])
  have bB : lobFun (-2) (x 1 * 256) ≤ 346950000 := by
    simpa using lobFun_add_le hB (t := x 1 * 256) (by simpa using (h256 1).1)
      (by push_cast; linarith [(h256 1).2])
  rw [lt_div_iff₀ cast_unit_pos, hsum]
  simp only [certificate, Int.cast_ofNat]
  by_cases hside : ∃ i : Fin 4, i ≠ 1 ∧ (x i * 256 ≤ 7 ∨ 98 ≤ x i * 256)
  · obtain ⟨i, hi, hcase⟩ := hside
    have bside : lobFun 1 (x i * 256) ≤ 84900000 := by
      rcases hcase with h | h
      · simpa using lobFun_add_le hA₀ (t := x i * 256) (by simpa using (h256 i).1)
          (by push_cast; linarith)
      · simpa using lobFun_add_le hA₁ (t := x i * 256) (by simpa using h)
          (by push_cast; linarith [(h256 i).2])
    obtain rfl | rfl | rfl : i = 0 ∨ i = 2 ∨ i = 3 := by omega
    · linarith [bA 2, bA 3]
    · linarith [bA 0, bA 3]
    · linarith [bA 0, bA 2]
  by_cases hmid : x 1 * 256 ≤ 176 ∨ 241 ≤ x 1 * 256
  · have bmid : lobFun (-2) (x 1 * 256) ≤ 258300000 := by
      rcases hmid with h | h
      · simpa using lobFun_add_le hB₀ (t := x 1 * 256) (by simpa using (h256 1).1)
          (by push_cast; linarith)
      · simpa using lobFun_add_le hB₁ (t := x 1 * 256) (by simpa using h)
          (by push_cast; linarith [(h256 1).2])
    linarith [bA 0, bA 2, bA 3]
  push Not at hside hmid
  obtain ⟨a₁, a₂⟩ := hside 0 (by decide)
  obtain ⟨c₁, c₂⟩ := hside 2 (by decide)
  obtain ⟨d₁, d₂⟩ := hside 3 (by decide)
  obtain ⟨b₁, b₂⟩ := hmid
  have hcut : (x 1 - x 2 - x 3) * 256 ≤ 46 := by
    by_contra hcut
    set W : Set (Fin 4 → ℝ) := {y | (7 < y 0 * 256 ∧ y 0 * 256 < 98) ∧
      (176 < y 1 * 256 ∧ y 1 * 256 < 241) ∧ (7 < y 2 * 256 ∧ y 2 * 256 < 98) ∧
      (7 < y 3 * 256 ∧ y 3 * 256 < 98) ∧ 46 < (y 1 - y 2 - y 3) * 256}
    have hW : IsOpen W := by
      refine IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_))) <;>
        first
          | exact (isOpen_lt continuous_const (by fun_prop)).and
              (isOpen_lt (by fun_prop) continuous_const)
          | exact isOpen_lt continuous_const (by fun_prop)
    refine hK (interior_maximal (fun y hy => ?_) hW
      ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩, lt_of_not_ge hcut⟩)
    obtain ⟨⟨p₀, q₀⟩, ⟨p₁, q₁⟩, ⟨p₂, q₂⟩, ⟨p₃, q₃⟩, p₄⟩ := hy
    refine ⟨fun i => ?_, fun j => ?_⟩
    · fin_cases i <;> simp [certificate, IntBox.range] <;> constructor <;> linarith
    · revert j
      show ∀ j : Fin 6, _
      intro j
      fin_cases j <;>
        simp [certificate, IntBox.range, sumData, DilogTerm.realArg, Fin.sum_univ_four] <;>
        constructor <;> linarith
  have bG : lobFun (-2) (x 1 * 256) + -2025000 * (x 1 * 256) ≤ -72050000 := by
    simpa using lobFun_add_le hG (t := x 1 * 256) (by push_cast; linarith) (by push_cast; linarith)
  have bF : ∀ i, 7 < x i * 256 → x i * 256 < 98 →
      lobFun 1 (x i * 256) + 2025000 * (x i * 256) ≤ 289800000 := fun i h1 h2 => by
    simpa using lobFun_add_le hF (t := x i * 256) (by push_cast; linarith) (by push_cast; linarith)
  linarith [bA 0, bF 2 c₁ c₂, bF 3 d₁ d₂]

/-! ### The certificate -/

/-- The tests on the shape, the value, the form, the lines and the plane. -/
theorem certificate_checkShape : certificate.checkShape sumData = true := by decide +kernel

/-- The value at the saddle is above the level. -/
theorem certificate_checkValue : certificate.checkValue sumData = true := by decide +kernel

/-- The form is positive on the region. -/
theorem certificate_checkConcave : certificate.checkConcave sumData = true := by decide +kernel

/-- The lines pass their test. -/
theorem certificate_checkLines : certificate.checkLines sumData = true := by decide +kernel

/-- The core is the region, so nothing is left to the plane. -/
theorem certificate_checkPlane : certificate.checkPlane sumData = true := by decide +kernel

/-- **The bounds at the saddle.** -/
theorem saddleBounds {u : ℂ} (hu : rootData.IsRoot u) :
    ∃ (K R₀ : Set (Fin 4 → ℝ)) (Y c r : ℝ),
      sumData.SaddleBounds (fun k => (saddleData.point u k).re)
        (fun k => (saddleData.point u k).im) K R₀ Y c r := by
  refine ⟨_, _, _, _, _, BoxCertificate.saddleBounds_of_outside certificate_checkShape
    certificate_checkValue certificate_checkConcave certificate_checkLines certificate_checkPlane
    (fun x hbox _ hK => realValue_lt hbox hK)
    (BoxCertificate.re_mem_of_holdsSaddle saddleData_check certificate_holdsSaddle hu)
    (BoxCertificate.im_mem_of_holdsSaddle certificate_holdsSaddle hu)
    (SaddleData.gradient_eq_zero (C := saddleData) hu saddleData_check)⟩

end VolumeConjecture.Expansion.SevenThree

end
