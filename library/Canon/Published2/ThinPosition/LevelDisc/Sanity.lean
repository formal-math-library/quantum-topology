/-
Tests for level discs, upper discs and lower discs.
-/
import Canon.Published2.ThinPosition
import Canon.Published2.ThinPosition.LevelDisc
import Canon.Lemmas.Links2.ThinPosition.RoundDisc
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tests for level discs

* The disc of a round circle in a vertical plane is cut by the level of its centre into an upper and
  a lower disc.  When the height is measured along the axis of the circle, its disc lies in a level,
  and half of it is a level disc that is neither upper nor lower.
* The two ends of the arc in the level are different points of the knot.  A knot with an upper disc
  has a point above the level, and a knot with a lower disc has one below it.
* A level disc transverse to the level is an upper disc exactly when the height increases across its
  arc in the level, and a lower disc exactly when it decreases; no disc is both.
* A level that touches the knot has no upper discs.
-/

namespace Published2.ThinPosition.LevelDisc.Sanity

open Set Filter Topology RoundDisc
open scoped Manifold ContDiff

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K : Knot.Link I M 1} {h : C^∞⟮I, M; ℝ⟯} {t : ℝ}
  {φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) I (ℂ × ℝ) M ∞}

/-- The height along the disc. -/
def discHeight (h : C^∞⟮I, M; ℝ⟯) (φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) I (ℂ × ℝ) M ∞) (z : ℂ) : ℝ :=
  h (φ (z, 0))

theorem contDiffAt_discHeight {z : ℂ} (hz : (z, (0 : ℝ)) ∈ φ.source) :
    ContDiffAt ℝ ∞ (discHeight h φ) z := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ (h ∘ φ) (z, 0) :=
    (h.contMDiff (φ (z, 0))).comp _ (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hz))
  exact ContDiffAt.comp (g := h ∘ φ) (f := fun w : ℂ => (w, (0 : ℝ))) z h1.contDiffAt
    (contDiffAt_id.prodMk contDiffAt_const)

/-- A level disc is embedded. -/
theorem injOn_halfDisc (hD : IsLevelDisc K h t φ) :
    InjOn (fun z : ℂ => φ (z, 0)) {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} := fun z hz w hw e =>
  congrArg Prod.fst (φ.injOn (hD z hz.1 hz.2).1 (hD w hw.1 hw.2).1 e)

/-- The image of the diameter lies in the level. -/
theorem height_diameter (hD : IsLevelDisc K h t φ) {s : ℝ} (hs : |s| ≤ 1) : h (φ (s, 0)) = t :=
  (hD s (by simpa using hs) (by simp)).2.2 (by simp)

/-- The arc of a level disc in the level ends in two different points of the knot. -/
theorem ends (hD : IsLevelDisc K h t φ) : φ (1, 0) ∈ K.carrier ∧ φ (-1, 0) ∈ K.carrier ∧
    h (φ (1, 0)) = t ∧ h (φ (-1, 0)) = t ∧ φ (1, 0) ≠ φ (-1, 0) := by
  obtain ⟨h1, h2, h3⟩ := hD 1 (by simp) (by simp)
  obtain ⟨h4, h5, h6⟩ := hD (-1) (by simp) (by simp)
  refine ⟨h2.2 (by simp), h5.2 (by simp), h3 (by simp), h6 (by simp), fun h7 => ?_⟩
  have h8 := congrArg (fun p : ℂ × ℝ => p.1.re) (φ.injOn h1 h4 h7)
  norm_num at h8

/-- A knot with an upper disc has a point above the level. -/
theorem exists_above (hD : IsUpperDisc K h t φ) : ∃ x ∈ K.carrier, t < h x := by
  obtain ⟨ε, hε, h1⟩ := hD.collar
  obtain ⟨y, hy0, hy1⟩ := exists_between (lt_min hε one_pos)
  have hn : ‖(⟨√(1 - y ^ 2), y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt, sub_add_cancel, Real.sqrt_one]
    nlinarith [hy1.trans_le (min_le_right ε 1)]
  exact ⟨_, (hD.isLevelDisc _ hn.le hy0.le).2.1.2 hn,
    h1 _ hn.le hy0 (hy1.trans_le (min_le_left ε 1))⟩

/-- A knot with a lower disc has a point below the level. -/
theorem exists_below (hD : IsLowerDisc K h t φ) : ∃ x ∈ K.carrier, h x < t := by
  obtain ⟨x, hx, h1⟩ := exists_above hD
  exact ⟨x, hx, neg_lt_neg_iff.1 h1⟩

/-- The half disc is convex, so the segment from a point of the diameter to its top stays in it. -/
theorem norm_segment_le {s y : ℝ} (hs : |s| ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖(s : ℂ) + y * (Complex.I - s)‖ ≤ 1 := by
  have h1 : (s : ℂ) + y * (Complex.I - s) = ((1 - y : ℝ) : ℂ) * s + (y : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hy0, Real.norm_of_nonneg (sub_nonneg.2 hy1), Real.norm_eq_abs]
  nlinarith

/-- The height does not change along the arc in the level. -/
theorem fderiv_one (hD : IsLevelDisc K h t φ) {s : ℝ} (hs : |s| ≤ 1) :
    fderiv ℝ (discHeight h φ) s 1 = 0 := by
  have hd : HasFDerivAt (discHeight h φ) (fderiv ℝ (discHeight h φ) s) ((s : ℝ) : ℂ) :=
    ((contDiffAt_discHeight (hD s (by simpa using hs) (by simp)).1).differentiableAt
      (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => discHeight h φ r) (fderiv ℝ (discHeight h φ) s 1) s :=
    hd.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivWithinAt (fun r : ℝ => discHeight h φ r) 0 (Icc (-1) 1) s :=
    (hasDerivWithinAt_const s (Icc (-1 : ℝ) 1) t).congr
      (fun r hr => height_diameter hD (abs_le.2 hr))
      (height_diameter hD hs)
  exact (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) s (abs_le.1 hs)).eq_deriv _
    h1.hasDerivWithinAt h2

/-- For a level transverse to the knot, a level disc is an upper disc exactly when it is transverse
to the level and the height increases across its arc in the level. -/
theorem isUpperDisc_iff : IsUpperDisc K h t φ ↔
    (∀ s, h (K 0 s) = t → deriv (fun r => h (K 0 r)) s ≠ 0) ∧ IsLevelDisc K h t φ ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.im → h (φ (z, 0)) = t →
      fderiv ℝ (fun w : ℂ => h (φ (w, 0))) z ≠ 0) ∧
    ∀ s : ℝ, |s| ≤ 1 → 0 < fderiv ℝ (fun w : ℂ => h (φ (w, 0))) s Complex.I := by
  change _ ↔ (∀ s, h (K 0 s) = t → deriv (fun r => h (K 0 r)) s ≠ 0) ∧ IsLevelDisc K h t φ ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.im → h (φ (z, 0)) = t → fderiv ℝ (discHeight h φ) z ≠ 0) ∧
    ∀ s : ℝ, |s| ≤ 1 → 0 < fderiv ℝ (discHeight h φ) s Complex.I
  constructor
  · intro hD
    refine ⟨hD.deriv_ne_zero, hD.isLevelDisc, hD.transverse, fun s hs => ?_⟩
    have h1 := fderiv_one hD.isLevelDisc hs
    have hd : HasFDerivAt (discHeight h φ) (fderiv ℝ (discHeight h φ) s) ((s : ℝ) : ℂ) :=
      ((contDiffAt_discHeight (hD.isLevelDisc s (by simpa using hs) (by simp)).1).differentiableAt
        (by simp)).hasFDerivAt
    refine lt_of_le_of_ne ?_ fun h2 => ?_
    · obtain ⟨ε, hε, hc⟩ := hD.collar
      have hg : HasDerivAt (fun y : ℝ => discHeight h φ (s + y * (Complex.I - s)))
          (fderiv ℝ (discHeight h φ) s Complex.I) 0 := by
        have h3 : HasDerivAt (fun y : ℝ => (s : ℂ) + y * (Complex.I - s)) (Complex.I - s) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Complex.I - s)
            |>.const_add (s : ℂ)
        have h4 : fderiv ℝ (discHeight h φ) s (Complex.I - s) =
            fderiv ℝ (discHeight h φ) s Complex.I := by
          have : (s : ℂ) = s • (1 : ℂ) := by simp
          rw [map_sub]
          nth_rewrite 3 [this]
          rw [map_smul, h1, smul_zero, sub_zero]
        have h5 : HasFDerivAt (discHeight h φ) (fderiv ℝ (discHeight h φ) s)
            ((s : ℂ) + ((0 : ℝ) : ℂ) * (Complex.I - s)) := by
          simpa using hd
        rw [← h4]
        exact h5.comp_hasDerivAt 0 h3
      have h5 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun y : ℝ =>
          discHeight h φ (s + y * (Complex.I - s))) 0 y := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with y hy
        have hy1 : y ≤ 1 := (hy.2.trans_le (min_le_right ε 1)).le
        have him : ((s : ℂ) + y * (Complex.I - s)).im = y := by simp
        have h6 := hc _ (norm_segment_le hs hy.1.le hy1) (him.symm ▸ hy.1)
          (him.symm ▸ hy.2.trans_le (min_le_left ε 1))
        have h7 : discHeight h φ (s + ((0 : ℝ) : ℂ) * (Complex.I - s)) = t := by
          rw [Complex.ofReal_zero, zero_mul, add_zero]
          exact height_diameter hD.isLevelDisc hs
        rw [slope_def_field, h7, sub_zero]
        exact div_nonneg (sub_nonneg.2 h6.le) hy.1.le
      exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left
        (nhdsWithin_mono _ fun y hy => hy.ne')) h5
    · refine hD.transverse s (by simpa using hs) (by simp)
        (height_diameter hD.isLevelDisc hs) ?_
      ext z
      have h3 : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        simp
      rw [h3]
      change fderiv ℝ (discHeight h φ) s _ = 0
      rw [map_add, map_smul, map_smul, h1, ← h2, smul_zero, smul_zero, add_zero]
  · rintro ⟨hK, hD, htr, hup⟩
    let S : Set ℂ := (fun s : ℝ => (s : ℂ)) '' Icc (-1) 1
    let U : Set ℂ := {z | (z, (0 : ℝ)) ∈ φ.source}
    have hU : IsOpen U := φ.open_source.preimage (by fun_prop)
    have hd : ContDiffOn ℝ ∞ (discHeight h φ) U := fun z hz =>
      (contDiffAt_discHeight hz).contDiffWithinAt
    have hV : IsOpen (U ∩ {z | 0 < fderiv ℝ (discHeight h φ) z Complex.I}) :=
      ((hd.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const).isOpen_inter_preimage
        hU isOpen_Ioi
    have hSV : S ⊆ U ∩ {z | 0 < fderiv ℝ (discHeight h φ) z Complex.I} := by
      rintro _ ⟨s, hs, rfl⟩
      have hs' := abs_le.2 hs
      exact ⟨(hD s (by simpa using hs') (by simp)).1, hup s hs'⟩
    obtain ⟨ε, hε, hεV⟩ :=
      (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open
      hV hSV
    refine ⟨hK, hD, htr, ε, hε, fun z hz hz0 hz1 => ?_⟩
    have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
    have hmem : ∀ y ∈ Icc 0 z.im, (z.re : ℂ) + y * Complex.I ∈
        U ∩ {z | 0 < fderiv ℝ (discHeight h φ) z Complex.I} := fun y hy => by
      refine hεV (Metric.mem_thickening_iff.2 ⟨z.re, ⟨z.re, abs_le.1 hre, rfl⟩, ?_⟩)
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hy.1]
      exact hy.2.trans_lt hz1
    have hder : ∀ y ∈ Icc 0 z.im, HasDerivAt (fun y : ℝ => discHeight h φ (z.re + y * Complex.I))
        (fderiv ℝ (discHeight h φ) (z.re + y * Complex.I) Complex.I) y := fun y hy => by
      have h3 : HasDerivAt (fun y : ℝ => (z.re : ℂ) + y * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
          |>.const_add (z.re : ℂ)
      exact ((contDiffAt_discHeight (hmem y hy).1).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt y h3
    have hmono :
        StrictMonoOn (fun y : ℝ => discHeight h φ (z.re + y * Complex.I)) (Icc 0 z.im) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 z.im)
        (fun y hy => (hder y hy).continuousAt.continuousWithinAt) fun y hy => ?_
      have hy' := interior_subset hy
      rw [(hder y hy').deriv]
      exact (hmem y hy').2
    have h4 := hmono (left_mem_Icc.2 hz0.le) (right_mem_Icc.2 hz0.le) hz0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.re_add_im] at h4
    exact (height_diameter hD hre).symm.trans_lt h4

/-- Turning up and down does not change what a level disc is. -/
theorem isLevelDisc_neg_iff : IsLevelDisc K (-h) (-t) φ ↔ IsLevelDisc K h t φ :=
  forall₃_congr fun _ _ _ => and_congr_right fun _ => and_congr_right fun _ =>
    imp_congr_right fun _ => neg_inj

/-- For a level transverse to the knot, a level disc is a lower disc exactly when it is transverse
to the level and the height decreases across its arc in the level. -/
theorem isLowerDisc_iff : IsLowerDisc K h t φ ↔
    (∀ s, h (K 0 s) = t → deriv (fun r => h (K 0 r)) s ≠ 0) ∧ IsLevelDisc K h t φ ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.im → h (φ (z, 0)) = t →
      fderiv ℝ (fun w : ℂ => h (φ (w, 0))) z ≠ 0) ∧
    ∀ s : ℝ, |s| ≤ 1 → fderiv ℝ (fun w : ℂ => h (φ (w, 0))) s Complex.I < 0 := by
  have h1 : ∀ z, fderiv ℝ (fun w : ℂ => -h (φ (w, 0))) z =
      -fderiv ℝ (fun w : ℂ => h (φ (w, 0))) z :=
    fun _ => fderiv_neg
  have h2 : ∀ x, (-h) x = -h x := fun _ => rfl
  have h3 : ∀ s, deriv (fun r => -h (K 0 r)) s = -deriv (fun r => h (K 0 r)) s :=
    fun _ => deriv.fun_neg
  unfold IsLowerDisc
  rw [isUpperDisc_iff, isLevelDisc_neg_iff]
  simp only [h1, h2, h3, neg_inj, ne_eq, neg_eq_zero, neg_apply, Left.neg_pos_iff]

/-- No disc is both an upper and a lower disc. -/
theorem not_isLowerDisc (hD : IsUpperDisc K h t φ) : ¬ IsLowerDisc K h t φ := fun hD' =>
  ((isUpperDisc_iff.1 hD).2.2.2 0 (by simp)).not_gt ((isLowerDisc_iff.1 hD').2.2.2 0 (by simp))

end General

/-! ### The disc of a round circle -/

/-- The height of the points of the disc. -/
theorem height_thickening (σ : ℤˣ) (z : ℂ) : height (thickening σ (z, 0)) = (σ : ℤ) * z.im := rfl

/-- The derivative of the height on the disc is not zero. -/
theorem fderiv_height_thickening_ne_zero (σ : ℤˣ) (z : ℂ) :
    fderiv ℝ (fun w : ℂ => height (thickening σ (w, 0))) z ≠ 0 := by
  have h1 : HasFDerivAt (fun w : ℂ => height (thickening σ (w, 0)))
      ((((σ : ℤˣ) : ℤ) : ℝ) • Complex.imCLM) z :=
    Complex.imCLM.hasFDerivAt.const_mul _
  rw [h1.fderiv]
  intro h2
  have h3 := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) h2
  obtain rfl | rfl := Int.units_eq_one_or σ <;> simp at h3

/-- Each half of the disc of the round circle is a level disc for the level of the centre. -/
theorem isLevelDisc_half (σ : ℤˣ) : IsLevelDisc Kontsevich.roundUnknot height 0 (thickening σ) :=
  fun z _ _ => ⟨trivial, thickening_mem_carrier_iff σ z, fun hz => by simp [height_thickening, hz]⟩

/-- The level of the centre is transverse to the round circle. -/
theorem deriv_height_ne_zero (s : ℝ) : height (Kontsevich.roundUnknot 0 s) = 0 →
    deriv (fun r => height (Kontsevich.roundUnknot 0 r)) s ≠ 0 := by
  change Real.sin s = 0 → deriv Real.sin s ≠ 0
  intro h1 h2
  rw [Real.deriv_sin] at h2
  simpa [h1, h2] using Real.sin_sq_add_cos_sq s

/-- The upper half of the disc of the round circle is an upper disc for the level of the centre. -/
theorem isUpperDisc_upperHalf : IsUpperDisc Kontsevich.roundUnknot height 0 (thickening 1) :=
  ⟨deriv_height_ne_zero, isLevelDisc_half 1, fun z _ _ _ => fderiv_height_thickening_ne_zero 1 z,
    1, one_pos, fun z _ hz _ => by simpa [height_thickening] using hz⟩

/-- The lower half of the disc of the round circle is a lower disc for the level of the centre. -/
theorem isLowerDisc_lowerHalf : IsLowerDisc Kontsevich.roundUnknot height 0 (thickening (-1)) := by
  refine isLowerDisc_iff.2 ⟨deriv_height_ne_zero, isLevelDisc_half (-1),
    fun z _ _ _ => fderiv_height_thickening_ne_zero (-1) z, fun s _ => ?_⟩
  have h1 : HasFDerivAt (fun w : ℂ => height (thickening (-1) (w, 0)))
      (((((-1 : ℤˣ) : ℤˣ) : ℤ) : ℝ) • Complex.imCLM) s :=
    Complex.imCLM.hasFDerivAt.const_mul _
  rw [h1.fderiv]
  simp

/-- A height that vanishes at the centre of the round circle and at its highest point. -/
def bentHeight : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  ⟨fun x => x 2 * (1 - x 2), ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.mul
    (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).contMDiff⟩

/-- For this height the level of the centre touches the round circle at its highest point, so it has
no upper discs. -/
theorem not_isUpperDisc_bentHeight :
    ¬ IsUpperDisc Kontsevich.roundUnknot bentHeight 0 (thickening 1) := by
  intro hD
  have h1 : ∀ s, bentHeight (Kontsevich.roundUnknot 0 s) = Real.sin s * (1 - Real.sin s) :=
    fun _ => rfl
  refine hD.deriv_ne_zero (Real.pi / 2) (by rw [h1, Real.sin_pi_div_two, sub_self, mul_zero]) ?_
  have h2 := (Real.hasDerivAt_sin (Real.pi / 2)).mul
    ((Real.hasDerivAt_sin (Real.pi / 2)).const_sub 1)
  rw [Real.cos_pi_div_two, zero_mul, neg_zero, mul_zero, add_zero] at h2
  exact h2.deriv

/-- The second coordinate as a height, measured along the axis of the round circle. -/
def axisHeight : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  ⟨fun x => x 1, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contMDiff⟩

/-- For the height along the axis, the disc of the round circle lies in a level.  Half of it is a
level disc, but neither an upper nor a lower one. -/
theorem flat : IsLevelDisc Kontsevich.roundUnknot axisHeight 0 (thickening 1) ∧
    ¬ IsUpperDisc Kontsevich.roundUnknot axisHeight 0 (thickening 1) ∧
    ¬ IsLowerDisc Kontsevich.roundUnknot axisHeight 0 (thickening 1) := by
  have h1 : ∀ z : ℂ, axisHeight (thickening 1 (z, 0)) = 0 := fun _ => rfl
  have hflat : ∀ x ∈ Kontsevich.roundUnknot.carrier, axisHeight x = 0 := fun x hx => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    rfl
  refine ⟨fun z _ _ => ⟨trivial, thickening_mem_carrier_iff 1 z, fun _ => h1 z⟩,
    fun hD => ?_, fun hD => ?_⟩
  · obtain ⟨x, hx, h2⟩ := exists_above hD
    exact h2.ne' (hflat x hx)
  · obtain ⟨x, hx, h2⟩ := exists_below hD
    exact h2.ne (hflat x hx)

end

end Published2.ThinPosition.LevelDisc.Sanity
