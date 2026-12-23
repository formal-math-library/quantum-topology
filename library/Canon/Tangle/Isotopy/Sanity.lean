/-
Tests of the isotopy relations of tangles: `TangleB.FixedEndIsotopic`, `TangleB.IsotopicB` and
`TangleB.FreeEndIsotopic`. Explicit isotopies and tangles that are not isotopic, the comparison
with boundary-fixing isotopies of the box, the equivalence relations, the invariants, the tensor
product and the product on classes, and the relation induced on unoriented tangles.
-/
import Canon.Tangle.Isotopy
import Canon.Tangle.EndWord
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.StrandFamilies
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Linking
import Canon.Lemmas.Tangle.CircleExamples
import Canon.Lemmas.Tangle.ClosedLinkIsotopy
import Canon.Lemmas.Tangle.HopfLinking
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.TensorIsotopy
import Canon.Lemmas.Tangle.ProductIsotopy

namespace TangleB

open Set
open scoped ContDiff

variable {a c : ℕ}

/-! ### Explicit isotopies -/

/-- The strand with an S-shaped hump, whose height is not monotone, is fixed-end isotopic to the
vertical strand with the same end points: the hump is pulled straight. -/
theorem fixedEndIsotopic_humpedStrand (h : ℝ) (hh : 0 < h) :
    (∀ t, (humpedStrand h hh 1 (right_mem_Icc.2 zero_le_one)).arc 0 t =
      (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t))) ∧
    (∀ t, (humpedStrand h hh 0 (left_mem_Icc.2 zero_le_one)).arc 0 t = (1 / 2, 0, h * (1 - t))) ∧
    (humpedStrand h hh 1 (right_mem_Icc.2 zero_le_one)).FixedEndIsotopic
      (humpedStrand h hh 0 (left_mem_Icc.2 zero_le_one)) := by
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rw [humpedStrand_arc]
    ring_nf
  · rw [humpedStrand_arc]
    simp
  · have hl : ∀ s : ℝ, 1 - Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
      ⟨by linarith [Real.smoothTransition.le_one s], by linarith [Real.smoothTransition.nonneg s]⟩
    refine ⟨fun s => humpedStrand h hh (1 - Real.smoothTransition s) (hl s),
      ⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => j.elim0⟩, fun s i => ?_, ?_, ?_⟩
    · have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      simp only [humpedStrand_arc]
      fun_prop
    · simp [humpedStrand_arc]
    · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0)
      simp [humpedStrand_arc]
    · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0)
      simp [humpedStrand_arc]

/-- Two straight strands in the same box, from `(x₀, 0, h)` to `(x₁, 0, 0)` and from `(y₀, 0, h)`
to `(y₁, 0, 0)`, are fixed-end isotopic only when they have the same end points. -/
theorem fixedEndIsotopic_slantedStrand_iff (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (x₀ x₁ y₀ y₁ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) w) (hx₁ : x₁ ∈ Ioo (0 : ℝ) w)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) w) (hy₁ : y₁ ∈ Ioo (0 : ℝ) w) :
    (∀ t, (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).arc 0 t =
      (x₀ + (x₁ - x₀) * t, 0, h * (1 - t))) ∧
    ((slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).FixedEndIsotopic
      (slantedStrand w h hw hh y₀ y₁ hy₀ hy₁) ↔ x₀ = y₀ ∧ x₁ = y₁) := by
  refine ⟨fun t => rfl, fun hiso => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := hiso.exists_perm_endPoint
    have e0 := hσ (0, false)
    have e1 := hσ (0, true)
    rw [Subsingleton.elim (σ 0) 0] at e0 e1
    simp only [endPoint, slantedStrand_arc] at e0 e1
    have a0 := congrArg Prod.fst e0
    have a1 := congrArg Prod.fst e1
    simp at a0 a1
    exact ⟨a0.symm, a1.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact FixedEndIsotopic.refl _

/-- A straight strand is isotopic to its image under the linear rescaling `(x, y, z) ↦
(k x, y, m z)` of the box, and fixed-end isotopic to it only when the rescaling is trivial. -/
theorem isotopic_slantedStrand_scale (w h k m : ℝ) (hw : 0 < w) (hh : 0 < h) (hk : 0 < k)
    (hm : 0 < m) (x₀ x₁ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) w) (hx₁ : x₁ ∈ Ioo (0 : ℝ) w) :
    (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).IsotopicB
      (slantedStrand (k * w) (m * h) (mul_pos hk hw) (mul_pos hm hh) (k * x₀) (k * x₁)
        (mem_Ioo.2 ⟨mul_pos hk hx₀.1, mul_lt_mul_of_pos_left hx₀.2 hk⟩)
        (mem_Ioo.2 ⟨mul_pos hk hx₁.1, mul_lt_mul_of_pos_left hx₁.2 hk⟩)) ∧
    ((slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).FixedEndIsotopic
      (slantedStrand (k * w) (m * h) (mul_pos hk hw) (mul_pos hm hh) (k * x₀) (k * x₁)
        (mem_Ioo.2 ⟨mul_pos hk hx₀.1, mul_lt_mul_of_pos_left hx₀.2 hk⟩)
        (mem_Ioo.2 ⟨mul_pos hk hx₁.1, mul_lt_mul_of_pos_left hx₁.2 hk⟩)) → k = 1 ∧ m = 1) := by
  have hmul : ∀ r : ℝ, 0 < r → IsIncrDiffeo fun x : ℝ => r * x := fun r hr =>
    ⟨contDiff_const.mul contDiff_id, fun t => by simpa using hr,
      fun y => ⟨y / r, by field_simp⟩⟩
  refine ⟨IsRescaling.isotopic ⟨fun x => k * x, fun z => m * z,
    IsRescalingVia.of_forall (hmul k hk) (hmul m hm) (mul_zero k) rfl (mul_zero m) rfl
      (fun i t => ?_) (fun j => j.elim0)⟩, fun hiso => ?_⟩
  · simp only [slantedStrand_arc]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show k * x₀ + (k * x₁ - k * x₀) * t = k * (x₀ + (x₁ - x₀) * t)
      ring
    · show m * h * (1 - t) = m * (h * (1 - t))
      ring
  · have e1 : w = k * w := hiso.width_eq
    have e2 : h = m * h := hiso.height_eq
    constructor
    · have : (k - 1) * w = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hw.ne'
    · have : (m - 1) * h = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hh.ne'

/-- Isotopy moves the end points by one increasing map on both faces: if two straight strands
are isotopic, the end points of one lie over each other, or in a given order, exactly when those
of the other do. In particular a vertical strand is not isotopic to a slanted one. -/
theorem isotopic_slantedStrand_imp (w h w' h' : ℝ) (hw : 0 < w) (hh : 0 < h) (hw' : 0 < w')
    (hh' : 0 < h') (x₀ x₁ y₀ y₁ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) w) (hx₁ : x₁ ∈ Ioo (0 : ℝ) w)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) w') (hy₁ : y₁ ∈ Ioo (0 : ℝ) w')
    (hiso : (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).IsotopicB
      (slantedStrand w' h' hw' hh' y₀ y₁ hy₀ hy₁)) :
    (x₀ = x₁ ↔ y₀ = y₁) ∧ (x₀ < x₁ ↔ y₀ < y₁) := by
  obtain ⟨T₁, ⟨f, g, hr⟩, hfe⟩ := hiso.exists_rescaling
  obtain ⟨σ, hσ⟩ := hfe.exists_perm_endPoint
  have e0 := hσ (0, false)
  have e1 := hσ (0, true)
  rw [Subsingleton.elim (σ 0) 0] at e0 e1
  simp only [endPoint, hr.arc_eq, slantedStrand_arc] at e0 e1
  have a0 : y₀ = f x₀ := by simpa using congrArg Prod.fst e0
  have a1 : y₁ = f x₁ := by simpa using congrArg Prod.fst e1
  have hf := hr.diffeo_fst.strictMono
  rw [a0, a1]
  exact ⟨hf.injective.eq_iff.symm, hf.lt_iff_lt.symm⟩

/-- With free ends, any two straight strands are isotopic, whatever their boxes: after a linear
rescaling of the box, the end points slide along the top and bottom lines. -/
theorem freeEndIsotopic_slantedStrand (w h w' h' : ℝ) (hw : 0 < w) (hh : 0 < h) (hw' : 0 < w')
    (hh' : 0 < h') (x₀ x₁ y₀ y₁ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) w) (hx₁ : x₁ ∈ Ioo (0 : ℝ) w)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) w') (hy₁ : y₁ ∈ Ioo (0 : ℝ) w') :
    (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).FreeEndIsotopic
      (slantedStrand w' h' hw' hh' y₀ y₁ hy₀ hy₁) := by
  have hmul : ∀ r : ℝ, 0 < r → IsIncrDiffeo fun x : ℝ => r * x := fun r hr =>
    ⟨contDiff_const.mul contDiff_id, fun t => by simpa using hr,
      fun y => ⟨y / r, by field_simp⟩⟩
  have hk : 0 < w' / w := div_pos hw' hw
  have hm : 0 < h' / h := div_pos hh' hh
  have hkw : w' / w * w = w' := by field_simp
  have hmh : h' / h * h = h' := by field_simp
  have hz : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) w → w' / w * x ∈ Ioo (0 : ℝ) w' := by
    intro x hx
    refine ⟨mul_pos hk hx.1, ?_⟩
    have := mul_lt_mul_of_pos_left hx.2 hk
    rwa [hkw] at this
  have hmem : ∀ {p q : ℝ}, p ∈ Ioo (0 : ℝ) w' → q ∈ Ioo (0 : ℝ) w' → ∀ s : ℝ,
      p + Real.smoothTransition s * (q - p) ∈ Ioo (0 : ℝ) w' := by
    intro p q hp hq s
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    have e : p + Real.smoothTransition s * (q - p) =
        (1 - Real.smoothTransition s) * p + Real.smoothTransition s * q := by ring
    rw [e]
    constructor
    · rcases h0.eq_or_lt with h0' | h0'
      · rw [← h0']
        simpa using hp.1
      · nlinarith [hp.1, hq.1]
    · rcases h0.eq_or_lt with h0' | h0'
      · rw [← h0']
        simpa using hp.2
      · nlinarith [hp.2, hq.2]
  refine ⟨slantedStrand w' h' hw' hh' (w' / w * x₀) (w' / w * x₁) (hz hx₀) (hz hx₁),
    ⟨fun x => w' / w * x, fun z => h' / h * z, IsRescalingVia.of_forall (hmul _ hk) (hmul _ hm)
      (mul_zero _) hkw (mul_zero _) hmh (fun i t => ?_) (fun j => j.elim0)⟩,
    fun s => slantedStrand w' h' hw' hh'
      (w' / w * x₀ + Real.smoothTransition s * (y₀ - w' / w * x₀))
      (w' / w * x₁ + Real.smoothTransition s * (y₁ - w' / w * x₁))
      (hmem (hz hx₀) hy₀ s) (hmem (hz hx₁) hy₁ s),
    ⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => j.elim0⟩, ?_, ?_⟩
  · simp only [slantedStrand_arc]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show w' / w * x₀ + (w' / w * x₁ - w' / w * x₀) * t = w' / w * (x₀ + (x₁ - x₀) * t)
      ring
    · show h' * (1 - t) = h' / h * (h * (1 - t))
      field_simp
  · have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    simp only [slantedStrand_arc]
    fun_prop
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0)
    simp [slantedStrand_arc]
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0)
    simp [slantedStrand_arc]

/-- The strand with a hump is isotopic to a vertical strand in a box of any size: the box is
rescaled and the hump pulled straight. -/
theorem isotopic_humpedStrand_slantedStrand (h w' h' : ℝ) (hh : 0 < h) (hw' : 0 < w')
    (hh' : 0 < h') :
    (humpedStrand h hh 1 (right_mem_Icc.2 zero_le_one)).IsotopicB
      (slantedStrand w' h' hw' hh' (w' / 2) (w' / 2) (mem_Ioo.2 ⟨half_pos hw', half_lt_self hw'⟩)
        (mem_Ioo.2 ⟨half_pos hw', half_lt_self hw'⟩)) := by
  have hmul : ∀ r : ℝ, 0 < r → IsIncrDiffeo fun x : ℝ => r * x := fun r hr =>
    ⟨contDiff_const.mul contDiff_id, fun t => by simpa using hr,
      fun y => ⟨y / r, by field_simp⟩⟩
  have hm : 0 < h' / h := div_pos hh' hh
  have hmh : h' / h * h = h' := by field_simp
  have h1 := (fixedEndIsotopic_humpedStrand h hh).2.2.isotopic
  have h2 : (humpedStrand h hh 0 (left_mem_Icc.2 zero_le_one)).IsotopicB
      (slantedStrand w' h' hw' hh' (w' / 2) (w' / 2) (mem_Ioo.2 ⟨half_pos hw', half_lt_self hw'⟩)
        (mem_Ioo.2 ⟨half_pos hw', half_lt_self hw'⟩)) := by
    refine IsRescaling.isotopic ⟨fun x => w' * x, fun z => h' / h * z,
      IsRescalingVia.of_forall (hmul _ hw') (hmul _ hm) (mul_zero _) (mul_one _) (mul_zero _) hmh
        (fun i t => ?_) (fun j => j.elim0)⟩
    simp only [humpedStrand_arc]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show w' / 2 + (w' / 2 - w' / 2) * t = w' * (1 / 2 + 0 / 4 * Real.sin (2 * Real.pi * t))
      ring
    · show h' * (1 - t) = h' / h * (h * (1 - t) - 0 * (h / 2) * Real.sin (2 * Real.pi * t))
      field_simp
      ring
  exact h1.trans h2

/-! ### Tangles that are not isotopic -/

/-- A strand directed upwards is not isotopic to a strand directed downwards, even with free
ends. -/
theorem not_freeEndIsotopic_risingStrand (h : ℝ) (hh : 0 < h) :
    (∀ t, (risingStrand h hh).arc 0 t = (1 / 2, 0, h * t)) ∧
    (∀ t, (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2) (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)).arc 0 t =
      (1 / 2, 0, h * (1 - t))) ∧
    ¬ (risingStrand h hh).FreeEndIsotopic
      (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2) (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)) := by
  refine ⟨fun t => rfl, fun t => ?_, fun hiso => ?_⟩
  · rw [slantedStrand_arc]
    simp
  · obtain ⟨σ, hσ⟩ := hiso.exists_endsMatch
    have key := hσ.isTopEnd_iff (0, false)
    rw [Subsingleton.elim (σ 0) 0] at key
    simp only [IsTopEnd, endPoint, slantedStrand_arc, risingStrand_arc] at key
    simp only [Bool.false_eq_true, if_false, mul_zero, sub_zero, mul_one, slantedStrand_height,
      risingStrand_height, true_iff] at key
    exact hh.ne key

/-- The half twist of two strands, which exchanges their lower end points, is not isotopic to
two vertical strands, even with free ends: end points cannot pass each other. -/
theorem not_freeEndIsotopic_twoHelix_pi (h : ℝ) (hh : 0 < h) :
    (∀ i, (twoHelix h hh Real.pi Real.sin_pi).arc i 0 = (twoHelix h hh 0 Real.sin_zero).arc i 0) ∧
    (twoHelix h hh Real.pi Real.sin_pi).arc 0 1 = (twoHelix h hh 0 Real.sin_zero).arc 1 1 ∧
    (twoHelix h hh Real.pi Real.sin_pi).arc 1 1 = (twoHelix h hh 0 Real.sin_zero).arc 0 1 ∧
    ¬ (twoHelix h hh Real.pi Real.sin_pi).FreeEndIsotopic (twoHelix h hh 0 Real.sin_zero) := by
  have r0 : twoHelixRadius 0 = -(1 / 4) := by simp [twoHelixRadius]
  have r1 : twoHelixRadius 1 = 1 / 4 := by simp [twoHelixRadius]
  have top : ∀ (a : ℝ) (ha : Real.sin a = 0) (i : Fin 2),
      (twoHelix h hh a ha).arc i 0 = (1 / 2 + twoHelixRadius i, 0, h) := by
    intro a ha i
    simp [twoHelix_arc]
  have botπ : ∀ i : Fin 2, (twoHelix h hh Real.pi Real.sin_pi).arc i 1 =
      (1 / 2 - twoHelixRadius i, 0, 0) := by
    intro i
    simp [twoHelix_arc, sub_eq_add_neg]
  have bot0 : ∀ i : Fin 2, (twoHelix h hh 0 Real.sin_zero).arc i 1 =
      (1 / 2 + twoHelixRadius i, 0, 0) := by
    intro i
    simp [twoHelix_arc]
  refine ⟨fun i => by rw [top, top], ?_, ?_, fun hiso => ?_⟩
  · rw [botπ, bot0, r0, r1]
    norm_num
  · rw [botπ, bot0, r0, r1]
    norm_num
  · obtain ⟨σ, hσ⟩ := hiso.exists_endsMatch
    have hT : ∀ (a : ℝ) (ha : Real.sin a = 0) (i : Fin 2),
        (twoHelix h hh a ha).IsTopEnd (i, false) := by
      intro a ha i
      simp [IsTopEnd, endPoint, top]
    have hB : ∀ (i : Fin 2), ¬ (twoHelix h hh Real.pi Real.sin_pi).IsTopEnd (i, true) := by
      intro i
      simp [IsTopEnd, endPoint, botπ, hh.ne]
    have h1 := hσ.2 (0, false) (1, false) (by simp [hT]) (by
      simp only [endPoint, Bool.false_eq_true, if_false, top, r0, r1]
      norm_num)
    have h2 := hσ.2 (1, true) (0, true) (by simp [hB]) (by
      simp only [endPoint, if_true, botπ, r0, r1]
      norm_num)
    simp only [endPoint, Bool.false_eq_true, if_false, top] at h1
    simp only [endPoint, if_true, bot0] at h2
    linarith

/-- The Hopf link, a horizontal circle and a circle in the plane `y = 0` through its centre, is
not isotopic to two circles lying side by side, in any of the three senses: the Gauss linking
integral of two closed components does not change in a smooth family of tangles. -/
theorem not_freeEndIsotopic_hopfCircles_splitCircles :
    hopfCircles.width = 3 ∧ hopfCircles.height = 2 ∧
    splitCircles.width = 3 ∧ splitCircles.height = 2 ∧
    (∀ t, hopfCircles.circle 0 t =
      (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 1 / 2 * Real.sin (2 * Real.pi * t), 1)) ∧
    (∀ t, hopfCircles.circle 1 t =
      (3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
    (∀ t, splitCircles.circle 0 t =
      (1 + 1 / 4 * Real.cos (2 * Real.pi * t), 1 / 4 * Real.sin (2 * Real.pi * t), 1)) ∧
    (∀ t, splitCircles.circle 1 t =
      (2 + 1 / 4 * Real.cos (2 * Real.pi * t), 1 / 4 * Real.sin (2 * Real.pi * t), 1)) ∧
    ¬ hopfCircles.FixedEndIsotopic splitCircles ∧ ¬ hopfCircles.IsotopicB splitCircles ∧
    ¬ hopfCircles.FreeEndIsotopic splitCircles := by
  refine ⟨rfl, rfl, rfl, rfl, fun t => rfl, fun t => rfl, fun t => rfl, fun t => rfl, ?_, ?_, ?_⟩
  · rintro ⟨F, hF, -, h0, h1⟩
    obtain ⟨τ, hτ⟩ := exists_perm_gaussLinking_eq h0 hF.2.2.2 h1
    have h := hτ 0 1 (by decide)
    rw [splitCircles_circle, gaussLinking_splitCircle, hopfCircles_circle] at h
    exact gaussLinking_hopfCircle_neg.ne h.symm
  · intro h
    obtain ⟨T₁, ⟨f, g, hf, hg, -, -, -, -, -, hc⟩, F, hF, -, h0, h1⟩ := h.exists_rescaling
    obtain ⟨τ, hτ⟩ := exists_perm_gaussLinking_eq_of_rescale hf hg hc h0 hF.2.2.2 h1
    have h := hτ 0 1 (by decide)
    rw [splitCircles_circle, gaussLinking_splitCircle, hopfCircles_circle] at h
    exact gaussLinking_hopfCircle_neg.ne h.symm
  · rintro ⟨T₁, ⟨f, g, hf, hg, -, -, -, -, -, hc⟩, F, hF, h0, h1⟩
    obtain ⟨τ, hτ⟩ := exists_perm_gaussLinking_eq_of_rescale hf hg hc h0 hF.2.2.2 h1
    have h := hτ 0 1 (by decide)
    rw [splitCircles_circle, gaussLinking_splitCircle, hopfCircles_circle] at h
    exact gaussLinking_hopfCircle_neg.ne h.symm

/-! ### Comparison with boundary-fixing isotopies of the box -/

/-- A boundary-fixing isotopy of the box `[0, w] × [-1, 1] × [0, h]`: a jointly smooth family
`H u`, `u ∈ ℝ`, of diffeomorphisms of space that starts at the identity, such that every `H u`
fixes the boundary of the box pointwise and maps the box into itself and its complement into
itself. -/
def IsBoxIsotopy (w h : ℝ) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
  ∀ u, (∃ K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧ Function.LeftInverse K (H u) ∧
      Function.RightInverse K (H u)) ∧
    (∀ x ∈ frontier (Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h)), H u x = x) ∧
    MapsTo (H u) (Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h))
      (Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h)) ∧
    MapsTo (H u) (Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h))ᶜ
      (Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h))ᶜ

/-- The map `Φ` of space carries the tangle `T` to the tangle `T'`, up to an orientation-preserving
change of parametrisation: composing the arcs and closed curves of `T` with `Φ` gives a tangle in
the box of `T` of which `T'` is a reparametrisation. -/
def IsImageUnder (T T' : TangleB a c) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ T₁ : TangleB a c, T₁.width = T.width ∧ T₁.height = T.height ∧
    (∀ i t, T₁.arc i t = Φ (T.arc i t)) ∧ (∀ j t, T₁.circle j t = Φ (T.circle j t)) ∧
    T₁.IsReparam T'

/-- The family `F` is a fixed-end isotopy from `T` to `T'` through tangles that are transverse to
the top and bottom faces: a smooth family with fixed end points that starts at a
reparametrisation of `T` and ends at one of `T'`, such that at every time the velocity of every
arc at its two end points has a non-zero height component. -/
def IsTransverseIsotopy (T T' : TangleB a c) (F : ℝ → TangleB a c) : Prop :=
  IsSmoothFamily F ∧ HasFixedEnds F ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T' ∧
    ∀ s i, (deriv ((F s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((F s).arc i) 1).2.2 ≠ 0

/-- If a boundary-fixing isotopy of the box of `T` ends with a map that carries `T` to `T'`, then
`T` and `T'` are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_isBoxIsotopy (T T' : TangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsBoxIsotopy T.width T.height H) (hT : IsImageUnder T T' (H 1)) :
    T.FixedEndIsotopic T' := by
  obtain ⟨T₁, hw, hh, harc, hcirc, hT₁⟩ := hT
  exact fixedEndIsotopic_of_isAmbientIsotopyRel_of_isReparam T T₁ T' H hH hw hh harc hcirc hT₁

/-- For tangles without arcs, that is, links in the box, fixed-end isotopy is exactly isotopy by
a boundary-fixing isotopy of the box. -/
theorem fixedEndIsotopic_iff_exists_isBoxIsotopy (T T' : TangleB 0 c) :
    T.FixedEndIsotopic T' ↔
      ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsBoxIsotopy T.width T.height H ∧
        IsImageUnder T T' (H 1) := by
  rw [fixedEndIsotopic_iff_exists_isAmbientIsotopyRel]
  constructor
  · rintro ⟨H, hH, T₁, hw, hh, hcirc, hT₁⟩
    exact ⟨H, hH, T₁, hw, hh, fun i => i.elim0, hcirc, hT₁⟩
  · rintro ⟨H, hH, T₁, hw, hh, -, hcirc, hT₁⟩
    exact ⟨H, hH, T₁, hw, hh, hcirc, hT₁⟩

/-- Isotopy extension for tangles transverse to the faces. A fixed-end isotopy through transverse
tangles makes `T` and `T'` fixed-end isotopic, and, for `T` transverse to the faces, such an
isotopy exists exactly when a boundary-fixing isotopy of the box ends with a map that carries `T`
to `T'`. -/
theorem exists_isTransverseIsotopy_iff (T T' : TangleB a c)
    (hT : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ((∃ F, IsTransverseIsotopy T T' F) → T.FixedEndIsotopic T') ∧
    ((∃ F, IsTransverseIsotopy T T' F) ↔
      ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsBoxIsotopy T.width T.height H ∧
        IsImageUnder T T' (H 1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF, hfix, h0, h1, -⟩
    exact ⟨F, hF, hfix, h0, h1⟩
  · refine Iff.trans ?_ (exists_transverse_family_iff_exists_isAmbientIsotopyRel T T' hT)
    constructor
    · rintro ⟨F, hF, hfix, h0, h1, htr⟩
      exact ⟨F, hF, hfix, htr, h0, h1⟩
    · rintro ⟨F, hF, hfix, htr, h0, h1⟩
      exact ⟨F, hF, hfix, h0, h1, htr⟩

/-! ### The equivalence relations and the implications between them -/

/-- Fixed-end isotopy is an equivalence relation. -/
theorem equivalence_fixedEndIsotopic : Equivalence (FixedEndIsotopic (a := a) (c := c)) :=
  fixedEndIsotopic_equivalence

/-- Isotopy is an equivalence relation. -/
theorem equivalence_isotopic : Equivalence (IsotopicB (a := a) (c := c)) :=
  isotopic_equivalence

/-- The generating step is an equivalence relation already: two tangles are isotopic exactly
when one rescaling of the box of the first makes it fixed-end isotopic to the second. -/
theorem isotopic_iff_exists_isRescaling {T T' : TangleB a c} :
    T.IsotopicB T' ↔ ∃ T₁ : TangleB a c, T.IsRescaling T₁ ∧ T₁.FixedEndIsotopic T' :=
  ⟨IsotopicB.exists_rescaling, fun ⟨_, hr, hfe⟩ => IsotopicB.of_rescaling hr hfe⟩

/-- Isotopy with free ends is an equivalence relation. -/
theorem equivalence_freeEndIsotopic : Equivalence (FreeEndIsotopic (a := a) (c := c)) :=
  freeEndIsotopic_equivalence

/-- A change of parametrisation is a fixed-end isotopy: the relation is one of oriented
tangles. -/
theorem fixedEndIsotopic_of_isReparam {T T' : TangleB a c} (h : T.IsReparam T') :
    T.FixedEndIsotopic T' :=
  h.fixedEndIsotopic

/-- Only the values of the arcs on `[0, 1]` enter: two tangles with the same box, the same closed
curves and arcs that agree on `[0, 1]` are fixed-end isotopic, isotopic and isotopic with free
ends, whatever the arcs do outside `[0, 1]`. -/
theorem fixedEndIsotopic_of_eqOn_Icc {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (harc : ∀ i, EqOn (T.arc i) (T'.arc i) (Icc 0 1))
    (hcirc : ∀ j, T.circle j = T'.circle j) :
    T.FixedEndIsotopic T' ∧ T.IsotopicB T' ∧ T.FreeEndIsotopic T' := by
  have h : T.IsReparam T' := ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun _ t => t, hw, hh,
    fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t ht => (harc i ht).symm⟩,
    fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun t => by rw [hcirc j]; rfl⟩⟩
  exact ⟨h.fixedEndIsotopic, h.fixedEndIsotopic.isotopic,
    h.fixedEndIsotopic.isotopic.freeEndIsotopic⟩

/-- Fixed-end isotopic tangles are isotopic, and isotopic tangles are isotopic with free
ends. -/
theorem isotopic_and_freeEndIsotopic_of_fixedEndIsotopic {T T' : TangleB a c}
    (h : T.FixedEndIsotopic T') : T.IsotopicB T' ∧ T.FreeEndIsotopic T' :=
  ⟨h.isotopic, h.isotopic.freeEndIsotopic⟩

/-- Isotopic tangles are isotopic with free ends. -/
theorem freeEndIsotopic_of_isotopic {T T' : TangleB a c} (h : T.IsotopicB T') :
    T.FreeEndIsotopic T' :=
  h.freeEndIsotopic

/-- The book's two relations agree where both apply: two tangles in one box with the same end
points, arc by arc, are isotopic (fixed-end isotopic after a rescaling
`(x, y, z) ↦ (f x, y, g z)` of the box of the first) if and only if they are fixed-end isotopic.
The rescaling keeps the box and permutes the end points in an increasing way, so it fixes each of
them, and it is then itself a fixed-end isotopy. -/
theorem isotopic_iff_fixedEndIsotopic_of_ends_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (he : ∀ i, T.arc i 0 = T'.arc i 0 ∧ T.arc i 1 = T'.arc i 1) :
    T.IsotopicB T' ↔ T.FixedEndIsotopic T' := by
  refine ⟨fun h => ?_, FixedEndIsotopic.isotopic⟩
  obtain ⟨T₁, ⟨f, g, hvia⟩, hfix⟩ := h.exists_rescaling
  have hw₁ : T₁.width = T.width := hfix.width_eq.trans hw.symm
  have hh₁ : T₁.height = T.height := hfix.height_eq.trans hh.symm
  obtain ⟨σ, hσ⟩ := hfix.exists_perm_endPoint
  have hee : ∀ e : Fin a × Bool, T.endPoint e = T'.endPoint e := by
    rintro ⟨i, b⟩
    cases b
    · exact (he i).1
    · exact (he i).2
  have hend : ∀ e : Fin a × Bool,
      T₁.endPoint e = (f (T.endPoint e).1, (T.endPoint e).2.1, g (T.endPoint e).2.2) :=
    fun e => hvia.arc_eq e.1 _
  have hfp : ∀ e : Fin a × Bool, f (T.endPoint e).1 = (T.endPoint e).1 := by
    refine hvia.diffeo_fst.strictMono.apply_eq_of_forall_apply_eq_perm
      (σ := Equiv.prodCongr σ (Equiv.refl Bool)) fun e => ?_
    have h0 := hσ e
    rw [hend e, ← hee] at h0
    exact (congrArg Prod.fst h0).symm
  have hgp : ∀ e : Fin a × Bool, g (T.endPoint e).2.2 = (T.endPoint e).2.2 := by
    intro e
    have hz : (T.endPoint e).2.2 = 0 ∨ (T.endPoint e).2.2 = T.height := by
      obtain ⟨i, b⟩ := e
      cases b
      · exact (T.arc_zero_mem i).2.2.2
      · exact (T.arc_one_mem i).2.2.2
    rcases hz with hz | hz
    · rw [hz, hvia.snd_zero]
    · rw [hz, hvia.snd_height, hh₁]
  have hfixed : ∀ e : Fin a × Bool, T₁.endPoint e = T.endPoint e := fun e => by
    rw [hend e, hfp e, hgp e]
  exact (hvia.fixedEndIsotopic hw₁ hh₁ fun i => ⟨hfixed (i, false), hfixed (i, true)⟩).trans hfix

/-! ### Invariants -/

/-- A fixed-end isotopy keeps the box and the end points of every arc, up to the numbering of the
arcs. -/
theorem box_and_ends_eq_of_fixedEndIsotopic {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    T.width = T'.width ∧ T.height = T'.height ∧
      ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.arc (σ i) 0 = T.arc i 0 ∧ T'.arc (σ i) 1 = T.arc i 1 := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  exact ⟨h.width_eq, h.height_eq, σ, fun i => ⟨hσ (i, false), hσ (i, true)⟩⟩

/-- The words of signs on the top and bottom lines are invariants of isotopy with free ends, and
so of isotopy and of fixed-end isotopy. -/
theorem topWord_botWord_eq_of_freeEndIsotopic {T T' : TangleB a c} (h : T.FreeEndIsotopic T') :
    T.topWord = T'.topWord ∧ T.botWord = T'.botWord :=
  ⟨h.topWord_eq, h.botWord_eq⟩

/-! ### The tensor product on classes -/

/-- The tensor product is well defined on fixed-end isotopy classes: if `T` is `T₁` placed to the
left of `T₂` and `T'` is `T₁'` placed to the left of `T₂'`, and the factors are fixed-end
isotopic, then `T` and `T'` are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_isTensor {a₁ c₁ a₂ c₂ : ℕ} {T₁ T₁' : TangleB a₁ c₁}
    {T₂ T₂' : TangleB a₂ c₂} {T T' : TangleB (a₁ + a₂) (c₁ + c₂)} (h : IsTensor T₁ T₂ T)
    (h' : IsTensor T₁' T₂' T') (h₁ : T₁.FixedEndIsotopic T₁') (h₂ : T₂.FixedEndIsotopic T₂') :
    T.FixedEndIsotopic T' :=
  h.fixedEndIsotopic h' h₁ h₂

/-- The tensor product is well defined on isotopy classes: tensor products of isotopic factors
are isotopic, although the boxes of the two factors may be rescaled in different ways. -/
theorem isotopic_of_isTensor {a₁ c₁ a₂ c₂ : ℕ} {T₁ T₁' : TangleB a₁ c₁} {T₂ T₂' : TangleB a₂ c₂}
    {T T' : TangleB (a₁ + a₂) (c₁ + c₂)} (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁' T₂' T')
    (h₁ : T₁.IsotopicB T₁') (h₂ : T₂.IsotopicB T₂') : T.IsotopicB T' :=
  h.isotopic h' h₁ h₂

/-- The tensor product is well defined on classes up to isotopy with free ends: tensor products
of factors that are isotopic with free ends are isotopic with free ends. -/
theorem freeEndIsotopic_of_isTensor {a₁ c₁ a₂ c₂ : ℕ} {T₁ T₁' : TangleB a₁ c₁}
    {T₂ T₂' : TangleB a₂ c₂} {T T' : TangleB (a₁ + a₂) (c₁ + c₂)} (h : IsTensor T₁ T₂ T)
    (h' : IsTensor T₁' T₂' T') (h₁ : T₁.FreeEndIsotopic T₁') (h₂ : T₂.FreeEndIsotopic T₂') :
    T.FreeEndIsotopic T' :=
  h.freeEndIsotopic h' h₁ h₂

/-! ### The product on classes -/

/-- The product is well defined on fixed-end isotopy classes: let `T` be `S₁` put on top of `S₂`
and `T'` be `S₁'` put on top of `S₂'`, where every arc of the four factors is vertical near both
of its end points.  If the factors are fixed-end isotopic, then `T` and `T'` are fixed-end
isotopic. -/
theorem fixedEndIsotopic_of_isProduct_vertical {a₁ c₁ a₂ c₂ : ℕ} {S₁ S₁' : TangleB a₁ c₁}
    {S₂ S₂' : TangleB a₂ c₂} {T T' : TangleB a c} (P : ∀ {a c : ℕ}, TangleB a c → Prop)
    (hP : ∀ {a c : ℕ} (T : TangleB a c), P T ↔ ∀ i, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0)
    (hv₁ : P S₁) (hv₁' : P S₁') (hv₂ : P S₂) (hv₂' : P S₂') (h : IsProduct S₁ S₂ T)
    (h' : IsProduct S₁' S₂' T') (h₁ : S₁.FixedEndIsotopic S₁') (h₂ : S₂.FixedEndIsotopic S₂') :
    T.FixedEndIsotopic T' :=
  h.fixedEndIsotopic h' ((hP S₁).1 hv₁) ((hP S₁').1 hv₁') ((hP S₂).1 hv₂) ((hP S₂').1 hv₂') h₁ h₂

/-- The product of two fixed-end isotopy classes exists and is unique: let two tangles of the
same width have no arc tangent to the top or bottom face at an end point, and let the arcs of
the first that start, or end, on its bottom line do so exactly at the points over which an arc
of the second ends, or starts, on its top line.  Then they are fixed-end isotopic to tangles
`S₁`, `S₂` with arcs vertical near their end points that have a product `T`; and whenever
`S₁'`, `S₂'` are two other such representatives with a product `T'`, the tangles `T` and `T'`
are fixed-end isotopic. -/
theorem exists_isProduct_class_unique {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (P : ∀ {a c : ℕ}, TangleB a c → Prop)
    (hP : ∀ {a c : ℕ} (T : TangleB a c), P T ↔ ∀ i, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0)
    (hw : T₁.width = T₂.width)
    (ht₁ : ∀ i, (deriv (T₁.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₁.arc i) 1).2.2 ≠ 0)
    (ht₂ : ∀ i, (deriv (T₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₂.arc i) 1).2.2 ≠ 0)
    (hup : ∀ x, (∃ i, T₁.arc i 0 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 1 = (x, 0, T₂.height))
    (hdown : ∀ x, (∃ i, T₁.arc i 1 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 0 = (x, 0, T₂.height)) :
    ∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.FixedEndIsotopic S₁ ∧ T₂.FixedEndIsotopic S₂ ∧ P S₁ ∧ P S₂ ∧ IsProduct S₁ S₂ T ∧
      ∀ (S₁' : TangleB a₁ c₁) (S₂' : TangleB a₂ c₂) (T' : TangleB m n), T₁.FixedEndIsotopic S₁' →
        T₂.FixedEndIsotopic S₂' → P S₁' → P S₂' → IsProduct S₁' S₂' T' →
        T.FixedEndIsotopic T' := by
  obtain ⟨S₁, S₂, m, n, T, i₁, i₂, hv₁, hv₂, hT, huniq⟩ :=
    exists_isProduct_forall_fixedEndIsotopic hw ht₁ ht₂ hup hdown
  exact ⟨S₁, S₂, m, n, T, i₁, i₂, (hP S₁).2 hv₁, (hP S₂).2 hv₂, hT,
    fun S₁' S₂' T' j₁ j₂ hv₁' hv₂' hT' =>
      (huniq S₁' S₂' j₁ j₂ ((hP S₁').1 hv₁') ((hP S₂').1 hv₂')).2 T' hT'⟩

/-! ### Unoriented tangles -/

/-- `T` and `T'` parametrise one unoriented tangle: they lie in the same box and have the same
image.  Their components may be numbered, parametrised and oriented differently. -/
def SameImage (T T' : TangleB a c) : Prop :=
  T.width = T'.width ∧ T.height = T'.height ∧ T.carrier = T'.carrier

/-- Isotopy with free ends of unoriented tangles: `T` is isotopic with free ends to some
parametrisation of the image of `T'`. -/
def UnorientedFreeEndIsotopic (T T' : TangleB a c) : Prop :=
  ∃ T'' : TangleB a c, SameImage T'' T' ∧ T.FreeEndIsotopic T''

/-- Whether a tangle is isotopic with free ends to a parametrisation of a given image does not
depend on its own parametrisation: the isotopy can be run with any components reversed. -/
theorem exists_sameImage_freeEndIsotopic_of_sameImage {T₁ T₂ T₃ : TangleB a c}
    (h₁₂ : SameImage T₁ T₂) (h : T₂.FreeEndIsotopic T₃) :
    ∃ D : TangleB a c, SameImage D T₃ ∧ T₁.FreeEndIsotopic D := by
  obtain ⟨s, r, hre⟩ := exists_isReparam_reverse_of_carrier_eq h₁₂.1 h₁₂.2.1 h₁₂.2.2
  obtain ⟨T₄, ⟨f, g, hr⟩, F, hF, h0, h1⟩ :=
    hre.fixedEndIsotopic.isotopic.freeEndIsotopic.trans h
  obtain ⟨s₁, r₁, h0'⟩ := h0.exists_reverse s r
  obtain ⟨s₂, r₂, h1'⟩ := h1.exists_reverse s₁ r₁
  refine ⟨T₃.reverse s₂ r₂, ⟨rfl, rfl, carrier_reverse _ _ _⟩, T₄.reverse s r, ?_,
    fun u => (F u).reverse s₁ r₁, hF.reverse s₁ r₁, h0', h1'⟩
  have hresc : ((T₁.reverse s r).reverse s r).IsRescaling (T₄.reverse s r) :=
    ⟨f, g, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      fun i t => hr.2.2.2.2.2.2.1 i _, fun j t => hr.2.2.2.2.2.2.2 j _⟩
  rwa [reverse_reverse] at hresc

/-- Two parametrisations of one unoriented tangle are isotopic as unoriented tangles. -/
theorem unorientedFreeEndIsotopic_of_sameImage {T T' : TangleB a c} (h : SameImage T T') :
    UnorientedFreeEndIsotopic T T' :=
  ⟨T, h, FreeEndIsotopic.refl T⟩

/-- Tangles that are isotopic with free ends are so as unoriented tangles. -/
theorem unorientedFreeEndIsotopic_of_freeEndIsotopic {T T' : TangleB a c}
    (h : T.FreeEndIsotopic T') : UnorientedFreeEndIsotopic T T' :=
  ⟨T', ⟨rfl, rfl, rfl⟩, h⟩

/-- Isotopy with free ends of unoriented tangles is an equivalence relation; in particular it
does not depend on the parametrisations chosen for the two images. -/
theorem equivalence_unorientedFreeEndIsotopic :
    Equivalence (UnorientedFreeEndIsotopic (a := a) (c := c)) := by
  refine ⟨fun T => ⟨T, ⟨rfl, rfl, rfl⟩, FreeEndIsotopic.refl T⟩, ?_, ?_⟩
  · rintro T T' ⟨D, hD, h⟩
    exact exists_sameImage_freeEndIsotopic_of_sameImage
      ⟨hD.1.symm, hD.2.1.symm, hD.2.2.symm⟩ h.symm
  · rintro T T' T'' ⟨D₁, hD₁, h₁⟩ ⟨D₂, hD₂, h₂⟩
    obtain ⟨D, hD, h₃⟩ := exists_sameImage_freeEndIsotopic_of_sameImage hD₁ h₂
    exact ⟨D, ⟨hD.1.trans hD₂.1, hD.2.1.trans hD₂.2.1, hD.2.2.trans hD₂.2.2⟩, h₁.trans h₃⟩

/-- The vertical strand directed upwards and the vertical strand directed downwards are not
isotopic with free ends, but they have the same image, the vertical interval over `(1/2, 0)`:
they are one unoriented tangle, the identity of the category of unoriented tangles on one
point. -/
theorem unorientedFreeEndIsotopic_risingStrand (h : ℝ) (hh : 0 < h) :
    (∀ t, (risingStrand h hh).arc 0 t = (1 / 2, 0, h * t)) ∧
    (∀ t, (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2) (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)).arc 0 t =
      (1 / 2, 0, h * (1 - t))) ∧
    SameImage (risingStrand h hh)
      (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2) (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)) ∧
    UnorientedFreeEndIsotopic (risingStrand h hh)
      (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2) (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)) := by
  have harc : ∀ t, (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)).arc 0 t = (1 / 2, 0, h * (1 - t)) := by
    intro t
    rw [slantedStrand_arc]
    simp
  have hsame : SameImage (risingStrand h hh)
      (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2) (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)) := by
    refine ⟨rfl, rfl, ?_⟩
    ext p
    simp only [carrier, mem_union, mem_iUnion, mem_image, mem_range, IsEmpty.exists_iff,
      or_false]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      refine ⟨0, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [harc, Subsingleton.elim i 0, risingStrand_arc]
      ring_nf
    · rintro ⟨i, t, ht, rfl⟩
      refine ⟨0, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [Subsingleton.elim i 0, harc, risingStrand_arc]
  exact ⟨fun t => rfl, harc, hsame, unorientedFreeEndIsotopic_of_sameImage hsame⟩

/-- The half twist of two strands is not isotopic with free ends to two vertical strands as an
unoriented tangle either: whatever the orientations, it joins the left upper end point to the
right lower one. -/
theorem not_unorientedFreeEndIsotopic_twoHelix_pi (h : ℝ) (hh : 0 < h) :
    ¬ UnorientedFreeEndIsotopic (twoHelix h hh Real.pi Real.sin_pi)
      (twoHelix h hh 0 Real.sin_zero) := by
  rintro ⟨D, hD, hiso⟩
  obtain ⟨s, r, hre⟩ := exists_isReparam_reverse_of_carrier_eq hD.1.symm hD.2.1.symm hD.2.2.symm
  obtain ⟨σ, hσ⟩ := (hiso.trans hre.symm.fixedEndIsotopic.isotopic.freeEndIsotopic).exists_endsMatch
  have r0 : twoHelixRadius 0 = -(1 / 4) := by simp [twoHelixRadius]
  have r1 : twoHelixRadius 1 = 1 / 4 := by simp [twoHelixRadius]
  have top : ∀ (a : ℝ) (ha : Real.sin a = 0) (i : Fin 2),
      (twoHelix h hh a ha).arc i 0 = (1 / 2 + twoHelixRadius i, 0, h) := by
    intro a ha i
    simp [twoHelix_arc]
  have botπ : ∀ i : Fin 2, (twoHelix h hh Real.pi Real.sin_pi).arc i 1 =
      (1 / 2 - twoHelixRadius i, 0, 0) := by
    intro i
    simp [twoHelix_arc, sub_eq_add_neg]
  have bot0 : ∀ i : Fin 2, (twoHelix h hh 0 Real.sin_zero).arc i 1 =
      (1 / 2 + twoHelixRadius i, 0, 0) := by
    intro i
    simp [twoHelix_arc]
  have hT : ∀ i : Fin 2, (twoHelix h hh Real.pi Real.sin_pi).IsTopEnd (i, false) := by
    intro i
    simp [IsTopEnd, endPoint, top]
  have hB : ∀ i : Fin 2, ¬ (twoHelix h hh Real.pi Real.sin_pi).IsTopEnd (i, true) := by
    intro i
    simp [IsTopEnd, endPoint, botπ, hh.ne]
  -- no arc of the second tangle is reversed: the arcs of the half twist start on the top face
  have hs : ∀ j : Fin 2, s j = false := by
    intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    have key := (hσ.isTopEnd_iff (i, false)).2 (hT i)
    by_contra hne
    rw [Bool.not_eq_false] at hne
    simp only [IsTopEnd, endPoint, Bool.false_eq_true, if_false, reverse_arc, hne, revParam,
      if_true, sub_zero, bot0, reverse_height] at key
    exact hh.ne key
  have h1 := hσ.2 (0, false) (1, false) (by simp [hT]) (by
    simp only [endPoint, Bool.false_eq_true, if_false, top, r0, r1]
    norm_num)
  have h2 := hσ.2 (1, true) (0, true) (by simp [hB]) (by
    simp only [endPoint, if_true, botπ, r0, r1]
    norm_num)
  simp only [endPoint, Bool.false_eq_true, if_false, reverse_arc, hs, revParam, top] at h1
  simp only [endPoint, if_true, reverse_arc, hs, revParam, Bool.false_eq_true, if_false,
    bot0] at h2
  linarith

/-! ### Tangles without arcs and links -/

open scoped Manifold in
/-- **Isotopic tangles have equivalent links of closed components.** The closed components of a
tangle, run with period `2π` instead of period `1`, form a link of `Canon.Knot.Basic`. A
fixed-end isotopy of tangles restricts to an isotopy of these links, up to the numbering and the
parametrisation of the components, so the two links are equivalent as oriented links with
unnumbered components. For tangles without arcs the link is the whole tangle. -/
theorem equivalent_link_of_fixedEndIsotopic {T T' : TangleB a c} (h : T.FixedEndIsotopic T')
    (L L' : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c)
    (hL : ∀ j t, L j t = T.circle j (t / (2 * Real.pi)))
    (hL' : ∀ j t, L' j t = T'.circle j (t / (2 * Real.pi))) : L.Equivalent L' := by
  have e : L = T.circleLink := Knot.Link.ext hL
  have e' : L' = T'.circleLink := Knot.Link.ext hL'
  rw [e, e']
  exact h.equivalent_circleLink

open scoped Manifold in
/-- **Isotopies of links inside the box are fixed-end isotopies of tangles without arcs.** Let
`F` be a smooth family of links with `c` components, all of whose members lie in the open box of
width `w` and height `h`. The tangles without arcs in that box whose closed curves are the
components of `F 0` and of `F 1`, run with period `1`, are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_link_family {w h : ℝ}
    (F : ℝ → Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c)
    (hF : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun p : ℝ × ℝ => F p.1 j p.2)
    (hbox : ∀ u j t, F u j t ∈ openBox w h) (T T' : TangleB 0 c)
    (hT : T.width = w ∧ T.height = h ∧ ∀ j t, T.circle j t = F 0 j (2 * Real.pi * t))
    (hT' : T'.width = w ∧ T'.height = h ∧ ∀ j t, T'.circle j t = F 1 j (2 * Real.pi * t)) :
    T.FixedEndIsotopic T' := by
  have hw : 0 < w := hT.1 ▸ T.width_pos
  have hh : 0 < h := hT.2.1 ▸ T.height_pos
  have e : T = ofLink w h hw hh (F 0) (hbox 0) :=
    ext_of hT.1 hT.2.1 (fun i => i.elim0) hT.2.2
  have e' : T' = ofLink w h hw hh (F 1) (hbox 1) :=
    ext_of hT'.1 hT'.2.1 (fun i => i.elim0) hT'.2.2
  rw [e, e']
  exact fixedEndIsotopic_ofLink_of_family hw hh F hF hbox

end TangleB
