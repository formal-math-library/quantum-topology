import Canon.Skein.Surface.ArcCurve
import Mathlib.Analysis.Complex.Convex

noncomputable section

namespace MonogonWidening

open Set Topology

/-- The Möbius map `z ↦ (1 + z)/(1 - z)`: the open disc onto the right half-plane.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
def mob (z : ℂ) : ℂ := (1 + z) / (1 - z)

/-- The inverse Möbius map `w ↦ (w - 1)/(w + 1)`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
def mobInv (w : ℂ) : ℂ := (w - 1) / (w + 1)

/-- `|1 - z|² > 0` for `z ≠ 1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem normSq_one_sub_pos {z : ℂ} (hz : z ≠ 1) : 0 < Complex.normSq (1 - z) :=
  Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm hz))

/-- `|w + 1|² > 0` for `w ≠ -1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem normSq_add_one_pos {w : ℂ} (hw : w ≠ -1) : 0 < Complex.normSq (w + 1) :=
  Complex.normSq_pos.2 fun h => hw (eq_neg_of_add_eq_zero_left h)

/-- `Re (mob z) · |1 - z|² = 1 - |z|²` for `z ≠ 1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem mob_re_mul (z : ℂ) (hz : z ≠ 1) :
    (mob z).re * Complex.normSq (1 - z) = 1 - Complex.normSq z := by
  have h := (normSq_one_sub_pos hz).ne'
  rw [mob, Complex.div_re]; field_simp; simp [Complex.normSq_apply]; ring

/-- `|mobInv w|² · |w + 1|² = |w + 1|² - 4 Re w` for `w ≠ -1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem mobInv_normSq_mul (w : ℂ) (hw : w ≠ -1) :
    Complex.normSq (mobInv w) * Complex.normSq (w + 1) = Complex.normSq (w + 1) - 4 * w.re := by
  have h := (normSq_add_one_pos hw).ne'
  rw [mobInv, Complex.normSq_div]; field_simp; simp [Complex.normSq_apply]; ring

/-- `mob ∘ mobInv = id` away from `-1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem mob_mobInv {w : ℂ} (hw : w ≠ -1) : mob (mobInv w) = w := by
  have h : w + 1 ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  rw [mob, mobInv]; field_simp; ring

/-- `mobInv ∘ mob = id` away from `1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem mobInv_mob {z : ℂ} (hz : z ≠ 1) : mobInv (mob z) = z := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [mob, mobInv]; field_simp; ring

/-- `mobInv w ≠ 1` for `w ≠ -1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem mobInv_ne_one {w : ℂ} (hw : w ≠ -1) : mobInv w ≠ 1 := by
  have h : w + 1 ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  rw [mobInv, Ne, div_eq_one_iff_eq h]; intro h'
  have : (-2 : ℂ) = 0 := by linear_combination h'
  norm_num at this

/-- A point of the closed right half-plane is not `-1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem ne_neg_one_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : w ≠ -1 := by
  rintro rfl; norm_num at hw

/-- `|z|² < 1 ↔ ‖z‖ < 1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem normSq_lt_one_iff {z : ℂ} : Complex.normSq z < 1 ↔ ‖z‖ < 1 := by
  rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)]

/-- `|z|² = 1 ↔ ‖z‖ = 1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem normSq_eq_one_iff {z : ℂ} : Complex.normSq z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

/-- A point of the open disc is not `1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem ne_one_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : z ≠ 1 := by rintro rfl; simp at hz

/-- `mob` takes the open disc into the open right half-plane.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem re_mob_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (mob z).re := by
  have h := mob_re_mul z (ne_one_of_norm_lt hz)
  have hN := normSq_one_sub_pos (ne_one_of_norm_lt hz)
  have h1 := normSq_lt_one_iff.2 hz
  nlinarith

/-- `mob` takes the circle minus `1` into the imaginary axis.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem re_mob_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : (mob z).re = 0 := by
  have h := mob_re_mul z h1
  rw [normSq_eq_one_iff.2 hz, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (normSq_one_sub_pos h1).ne'

/-- `mobInv` takes the open right half-plane into the open disc.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem norm_mobInv_lt {w : ℂ} (hw : 0 < w.re) : ‖mobInv w‖ < 1 := by
  have h := mobInv_normSq_mul w (ne_neg_one_of_re_nonneg hw.le)
  have hN := normSq_add_one_pos (ne_neg_one_of_re_nonneg hw.le)
  rw [← normSq_lt_one_iff]; nlinarith

/-- `mobInv` takes the imaginary axis into the unit circle.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem norm_mobInv_eq {w : ℂ} (hw : w.re = 0) : ‖mobInv w‖ = 1 := by
  have h := mobInv_normSq_mul w (ne_neg_one_of_re_nonneg hw.ge)
  have hN := normSq_add_one_pos (ne_neg_one_of_re_nonneg hw.ge)
  rw [← normSq_eq_one_iff]
  rw [hw, mul_zero, sub_zero] at h
  exact (mul_eq_right₀ hN.ne').1 h

/-- `φ` restricted to `s` is an embedding if `φ` is continuous on `s` and has a left inverse
continuous on `φ '' s`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem isEmbedding_domRestrict {s : Set ℂ} {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ s)
    (hψ : ContinuousOn ψ (φ '' s)) (h : ∀ z ∈ s, ψ (φ z) = z) : IsEmbedding (s.domRestrict φ) := by
  let e : s → φ '' s := fun z => ⟨φ z, mem_image_of_mem _ z.2⟩
  have he : Continuous e := hφ.domRestrict.subtype_mk _
  have hg : Continuous fun w : φ '' s => ψ w := hψ.domRestrict
  have hc : (fun w : φ '' s => ψ w) ∘ e = Subtype.val := funext fun z => h z z.2
  have hi : IsInducing e := IsInducing.of_comp he hg (hc ▸ IsInducing.subtypeVal)
  refine ⟨IsInducing.subtypeVal.comp hi, fun a b hab => ?_⟩
  have := congrArg ψ hab
  simp only [domRestrict_apply] at this
  exact Subtype.ext (by rw [← h a a.2, ← h b b.2]; exact this)

/-- The component of `x ∈ A` in `s` is `A` if `A ⊆ s` is preconnected and an open `u ∋ x` cuts
`s ∩ u = A` off from the rest of `s`, covered by an open `v` disjoint from `u`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem connectedComponentIn_eq_of {Y : Type*} [TopologicalSpace Y] {s A u v : Set Y} {x : Y}
    (hA : IsPreconnected A) (hx : x ∈ A) (hAs : A ⊆ s) (hu : IsOpen u) (hv : IsOpen v)
    (huv : Disjoint u v) (hs : s ⊆ u ∪ v) (hsu : s ∩ u ⊆ A) (hxu : x ∈ u) :
    connectedComponentIn s x = A := by
  refine Subset.antisymm (fun y hy => hsu ⟨connectedComponentIn_subset _ _ hy, ?_⟩)
    (hA.subset_connectedComponentIn hx hAs)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
    ((connectedComponentIn_subset _ _).trans hs) ⟨x, mem_connectedComponentIn (hAs hx), hxu⟩ hy

/-- `mob` is continuous away from `1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem continuousOn_mob : ContinuousOn mob {z | z ≠ 1} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz => sub_ne_zero.2 (Ne.symm hz)

/-- `mobInv` is continuous away from `-1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem continuousOn_mobInv : ContinuousOn mobInv {w | w ≠ -1} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hw h => hw (eq_neg_of_add_eq_zero_left h)

/-- The imaginary axis is preconnected.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem isPreconnected_re_eq_zero : IsPreconnected {w : ℂ | w.re = 0} := by
  have e : {w : ℂ | w.re = 0} = {w | w.re ≤ 0} ∩ {w | 0 ≤ w.re} := by
    ext; simp [le_antisymm_iff]
  rw [e]; exact ((convex_halfSpace_re_le 0).inter (convex_halfSpace_re_ge 0)).isPreconnected

/-- `φ` restricted to `s` is a proper map if `φ` is continuous on `s`, has a left inverse continuous
on `φ '' s`, and
`φ '' s` is closed: it is then a closed embedding.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem isProperMap_domRestrict {s : Set ℂ} {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ s)
    (hψ : ContinuousOn ψ (φ '' s)) (h : ∀ z ∈ s, ψ (φ z) = z) (hc : IsClosed (φ '' s)) :
    IsProperMap (s.domRestrict φ) :=
  (IsClosedEmbedding.mk (isEmbedding_domRestrict hφ hψ h)
    (by rw [range_domRestrict]; exact hc)).isProperMap

/-- `mob` takes the closed disc minus `1` into the closed right half-plane.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem re_mob_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) : 0 ≤ (mob z).re := by
  have h := mob_re_mul z h1
  have hN := normSq_one_sub_pos h1
  have h2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  nlinarith

/-- `mob` takes the closed disc minus `1` onto the closed right half-plane.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem image_mob_closedBall :
    mob '' (Metric.closedBall (0 : ℂ) 1 \ {z | z ^ 1 = 1}) = {w | 0 ≤ w.re} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, h1⟩, rfl⟩
    exact re_mob_nonneg (mem_closedBall_zero_iff.1 hz) (by simpa using h1)
  · intro (hw : 0 ≤ w.re)
    refine ⟨mobInv w, ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩, mob_mobInv (ne_neg_one_of_re_nonneg hw)⟩
    · rcases hw.lt_or_eq with h | h
      · exact (norm_mobInv_lt h).le
      · exact (norm_mobInv_eq h.symm).le
    · simpa using mobInv_ne_one (ne_neg_one_of_re_nonneg hw)

/-- The circle minus `1` is the image of the imaginary axis under `mobInv`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem sphere_diff_one_eq :
    Metric.sphere (0 : ℂ) 1 \ {z | z ^ 1 = 1} = mobInv '' {w | w.re = 0} := by
  ext z
  simp only [Set.mem_sdiff, mem_sphere_zero_iff_norm, mem_ofPred_eq, pow_one, mem_image]
  constructor
  · rintro ⟨hz, h1⟩; exact ⟨mob z, re_mob_eq_zero hz h1, mobInv_mob h1⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨norm_mobInv_eq hw, mobInv_ne_one (ne_neg_one_of_re_nonneg hw.ge)⟩

/-- The line-and-point set `C`: the imaginary axis together with the stray point `-1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
def axisAndPoint : Set ℂ := {w | w.re = 0} ∪ {-1}

/-- The right half-plane is a monogon of the imaginary axis with the stray point `-1`: the point
lies in the open left half-plane, across the axis, and meets no side.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem isComplementaryMonogon_axisAndPoint :
    IsComplementaryMonogon axisAndPoint {w | 0 < w.re} := by
  have hs := sphere_diff_one_eq
  have hsc : IsPreconnected (Metric.sphere (0 : ℂ) 1 \ {z | z ^ 1 = 1}) := by
    rw [hs]
    exact isPreconnected_re_eq_zero.image _
      (continuousOn_mobInv.mono fun w hw => ne_neg_one_of_re_nonneg (le_of_eq (Eq.symm hw)))
  have hC : ∀ w : ℂ, w ∉ axisAndPoint → w.re ≠ 0 := fun w hw h => hw (Or.inl h)
  have hnm : ∀ w : ℂ, 0 < w.re → w ∉ axisAndPoint := by
    rintro w hw (h | h)
    · exact hw.ne' h
    · rw [mem_singleton_iff.1 h] at hw; norm_num at hw
  refine ⟨⟨1, hnm 1 (by norm_num), ?_⟩, mob, continuousOn_mob.mono fun z hz => by simpa using hz.2,
    ?_, ?_, ?_, fun z hz => ?_⟩
  · refine (connectedComponentIn_eq_of (convex_halfSpace_re_gt 0).isPreconnected (by simp)
      (fun w hw => hnm w hw) (isOpen_lt continuous_const Complex.continuous_re)
      (isOpen_lt Complex.continuous_re continuous_const)
      (disjoint_left.2 fun w (h₁ : 0 < w.re) (h₂ : w.re < 0) => lt_asymm h₁ h₂)
      (fun w hw => show 0 < w.re ∨ w.re < 0 from (lt_or_gt_of_ne (hC w hw)).symm)
      (fun w hw => hw.2) (by simp)).symm
  · refine isProperMap_domRestrict (continuousOn_mob.mono fun z hz => by simpa using hz.2)
      (continuousOn_mobInv.mono fun w hw => ?_) (fun z hz => mobInv_mob (by simpa using hz.2)) ?_
    · rw [image_mob_closedBall] at hw
      exact ne_neg_one_of_re_nonneg hw
    · rw [image_mob_closedBall]
      exact isClosed_le continuous_const Complex.continuous_re
  · refine isEmbedding_domRestrict
      (continuousOn_mob.mono fun z hz => ne_one_of_norm_lt (mem_ball_zero_iff.1 hz))
      (continuousOn_mobInv.mono ?_)
      fun z hz => mobInv_mob (ne_one_of_norm_lt (mem_ball_zero_iff.1 hz))
    rintro _ ⟨z, hz, rfl⟩
    exact ne_neg_one_of_re_nonneg (re_mob_pos (mem_ball_zero_iff.1 hz)).le
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact re_mob_pos (mem_ball_zero_iff.1 hz)
    · intro hw
      exact ⟨mobInv w, mem_ball_zero_iff.2 (norm_mobInv_lt hw),
        mob_mobInv (ne_neg_one_of_re_nonneg (le_of_lt hw))⟩
  · have hz1 : z ≠ 1 := by simpa using hz.2
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.1
    rw [hsc.connectedComponentIn hz]
    refine ⟨isEmbedding_domRestrict (continuousOn_mob.mono fun z hz => by simpa using hz.2)
      (continuousOn_mobInv.mono ?_) fun z hz => mobInv_mob (by simpa using hz.2), ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ne_neg_one_of_re_nonneg
        (re_mob_eq_zero (mem_sphere_zero_iff_norm.1 hz.1) (by simpa using hz.2)).ge
    · have hcomp : connectedComponentIn axisAndPoint (mob z) = {w | w.re = 0} := by
        refine connectedComponentIn_eq_of (u := {w : ℂ | -1 / 2 < w.re})
          (v := {w : ℂ | w.re < -1 / 2}) isPreconnected_re_eq_zero (re_mob_eq_zero hzn hz1)
          subset_union_left (isOpen_lt continuous_const Complex.continuous_re)
          (isOpen_lt Complex.continuous_re continuous_const)
          (disjoint_left.2 fun w (h₁ : -1 / 2 < w.re) (h₂ : w.re < -1 / 2) => lt_asymm h₁ h₂)
          ?_ ?_ ?_
        · rintro w (h | h)
          · left; show -1 / 2 < w.re; rw [show w.re = 0 from h]; norm_num
          · right; show w.re < -1 / 2; rw [mem_singleton_iff.1 h]; norm_num
        · rintro w ⟨h | h, (hu : -1 / 2 < w.re)⟩
          · exact h
          · rw [mem_singleton_iff.1 h] at hu; norm_num at hu
        · show -1 / 2 < (mob z).re
          rw [re_mob_eq_zero hzn hz1]; norm_num
      rw [hcomp, hs, image_image]
      exact (image_congr fun w hw => mob_mobInv (ne_neg_one_of_re_nonneg (le_of_eq
        (Eq.symm hw)))).trans (image_id' _)

/-- The component of `-1` in `C` is the point `{-1}`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem connectedComponentIn_axisAndPoint_neg_one :
    connectedComponentIn axisAndPoint (-1) = {-1} := by
  refine connectedComponentIn_eq_of (u := {w : ℂ | w.re < -1 / 2})
    (v := {w : ℂ | -1 / 2 < w.re}) isPreconnected_singleton rfl
    (singleton_subset_iff.2 (Or.inr rfl)) (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re)
    (disjoint_left.2 fun w (h₁ : w.re < -1 / 2) (h₂ : -1 / 2 < w.re) => lt_asymm h₁ h₂) ?_ ?_ ?_
  · rintro w (h | h)
    · right; show -1 / 2 < w.re; rw [show w.re = 0 from h]; norm_num
    · left; show w.re < -1 / 2; rw [mem_singleton_iff.1 h]; norm_num
  · rintro w ⟨h | h, (hu : w.re < -1 / 2)⟩
    · rw [show w.re = 0 from h] at hu; norm_num at hu
    · exact h
  · show (-1 : ℂ).re < -1 / 2
    norm_num

/-- `C` is no system of lines: its component `{-1}` is not homeomorphic to `ℝ`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem axisAndPoint_not_lines :
    ¬ ∀ x ∈ axisAndPoint, Nonempty (connectedComponentIn axisAndPoint x ≃ₜ ℝ) := by
  intro h
  obtain ⟨e⟩ := h (-1) (Or.inr rfl)
  have key : ∀ y ∈ connectedComponentIn axisAndPoint (-1), y = -1 := by
    rw [connectedComponentIn_axisAndPoint_neg_one]
    exact fun y hy => hy
  exact zero_ne_one (e.symm.injective
    (Subtype.ext ((key _ (e.symm 0).2).trans (key _ (e.symm 1).2).symm)))

/-- The witness together: the right half-plane is a monogon of `C`, as an ideal polygon with one
boundary puncture, and `C` is no system of lines.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-monogon. -/
theorem isComplementaryMonogon_outside_range :
    IsComplementaryMonogon axisAndPoint {w | 0 < w.re} ∧
      IsComplementaryIdealPolygon axisAndPoint {w | 0 < w.re} 1 ∧
      ¬ ∀ x ∈ axisAndPoint, Nonempty (connectedComponentIn axisAndPoint x ≃ₜ ℝ) :=
  ⟨isComplementaryMonogon_axisAndPoint, isComplementaryMonogon_axisAndPoint,
    axisAndPoint_not_lines⟩

end MonogonWidening
