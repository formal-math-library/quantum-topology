/-
Tests for the Teichmüller space of complete hyperbolic metrics of finite area.
-/
import Canon.Teichmuller.FiniteArea
import Canon.Lemmas.Hyperbolic.ConvexCore
import Canon.Lemmas.Hyperbolic.SphereThreePlane
import Canon.Lemmas.Hyperbolic.AnnulusDegeneration
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Lemmas.Teichmuller.Penner.DeckLoop
import Canon.Lemmas.Teichmuller.Penner.LengthTrace
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Canon.Lemmas.Teichmuller.Penner.VaryingLength
import Canon.Lemmas.Surface.PuncturedTriangulationCount
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups

/-!
# Tests for finite-area hyperbolic metrics up to isotopy

Example: the plane without two points, uniformised by the level two group, has finite area, so
its Teichmüller space has a point.  Failures: the hyperbolic plane itself and the annulus have infinite area, a
constant map is no uniformisation, nor is the projection to the modular curve, which has cone
points.  The area of a cusp region of width `w` above height `h` is `w / h`.  Properties: metrics that differ by an isometry of the plane or
by a homeomorphism isotopic to the identity give one point; the length of the curve of a
dilation by `μ` is `log μ`, that of the curve of a translation is `0`; homeomorphisms act on
points and lengths naturally.  On the once-punctured torus the space is more than a point: a
length varies along a continuous path, and the homeomorphism of order three moves a point, to
another one than its inverse does.  The space is Hausdorff and connected, and times the
horocycle lengths it is a Euclidean space of dimension `6g - 6 + 3n`.
-/

noncomputable section

namespace Teichmuller.FiniteAreaSanity

open UpperHalfPlane Topology MeasureTheory
open scoped MatrixGroups ContinuousMap

open Hyperbolic.Pleated Surface Surface.PointPush FareySet.Modular Hyperbolic.PlaneConvexity

/-- The half-strip `|x| ≤ 1`, `y ≥ 1/2` has finite area. -/
theorem volume_strip : volume {z : ℍ | |z.re| ≤ 1 ∧ 1 / 2 ≤ z.im} < ⊤ := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  set B : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-1) 1 ×ˢ Set.Ioi (1 / 4 : ℝ))
  have hsub : (↑) '' {z : ℍ | |z.re| ≤ 1 ∧ 1 / 2 ≤ z.im} ⊆ B := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨abs_le.1 h1, ?_⟩
    change (1 / 4 : ℝ) < z.im
    linarith
  refine (lintegral_mono_set hsub).trans_lt ?_
  have hB : MeasurableSet (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi (1 / 4 : ℝ)) :=
    measurableSet_Icc.prod measurableSet_Ioi
  have e := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage hB
    (f := fun q : ℝ × ℝ => ((((1 / ‖q.2‖₊) ^ 2 : NNReal)) : ENNReal)) (by fun_prop)
  refine lt_of_eq_of_lt e ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  refine ENNReal.mul_lt_top ?_ (by simp)
  have hi : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Set.Ioi (1 / 4)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  refine lt_of_le_of_lt (le_of_eq ?_) hi.2
  refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : (1 / 4 : ℝ) < y) => ?_
  have hy0 : (0 : ℝ) < y := by linarith
  rw [enorm_eq_nnnorm]
  congr 1
  ext
  simp [Real.rpow_neg hy0.le, abs_of_pos hy0]

/-- The translation `z ↦ z + c` as a matrix. -/
def shift (c : ℝ) : SL(2, ℝ) := ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The half turn `z ↦ -1 / z` as a matrix. -/
def turn : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The translation in coordinates. -/
theorem coe_shift_smul (c : ℝ) (z : ℍ) : ((shift c • z : ℍ) : ℂ) = (z : ℂ) + c := by
  rw [sl2_smul_coe]; simp [shift]

/-- The half turn in coordinates. -/
theorem coe_turn_smul (z : ℍ) : ((turn • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [sl2_smul_coe]; simp [turn]

/-- The half turn moves the part of the disc of radius one below height one half that lies
outside the discs of radius one half about `±1/2` into the half-strip. -/
theorem half_mem (u : ℍ) (hx : -(1 / 2) ≤ u.re) (hx' : u.re ≤ 1 / 2) (hy : u.im ≤ 1 / 2)
    (ho : |u.re| * (1 - |u.re|) ≤ u.im * u.im) :
    turn • u ∈ {z : ℍ | |z.re| ≤ 1 ∧ 1 / 2 ≤ z.im} := by
  have := u.im_pos
  have hn : 0 < u.re * u.re + u.im * u.im := by nlinarith
  have ha : |u.re| ≤ 1 / 2 := abs_le.2 ⟨hx, hx'⟩
  have hsq : |u.re| * |u.re| = u.re * u.re := abs_mul_abs_self _
  refine ⟨?_, ?_⟩
  · rw [← coe_re, coe_turn_smul]
    simp [Complex.div_re, Complex.normSq_apply, abs_div, abs_of_pos hn]
    rw [div_le_one hn]
    nlinarith
  · rw [← coe_im, coe_turn_smul]
    simp [Complex.div_im, Complex.normSq_apply]
    rw [neg_div, neg_neg, le_div_iff₀ hn]
    nlinarith [abs_nonneg u.re]

/-- A Möbius transformation keeps the area of a set. -/
theorem volume_smul_set (g : SL(2, ℝ)) (K : Set ℍ) :
    volume ((fun z : ℍ => g • z) '' K) = volume K :=
  measure_smul (μ := (volume : Measure ℍ)) (Matrix.SpecialLinearGroup.toGL g) K

/-- The two tiles of the level two group have finite area together. -/
theorem volume_tiles : volume (sphereTile 0 ∪ sphereTile 1) < ⊤ := by
  set K : Set ℍ := {z : ℍ | |z.re| ≤ 1 ∧ 1 / 2 ≤ z.im}
  have hK : ∀ g : SL(2, ℝ), volume ((fun z : ℍ => g • z) '' K) < ⊤ := fun g =>
    (volume_smul_set g K).trans_lt volume_strip
  have key : ∀ i : Fin 2, sphereTile i ⊆
      (fun z : ℍ => shift (-(i : ℕ)) • z) '' K ∪
      (fun z : ℍ => (shift (-(i : ℕ)) * turn) • z) '' K ∪
      (fun z : ℍ => (shift (1 - (i : ℕ)) * turn) • z) '' K := by
    intro i z ⟨h0, h1, h2⟩
    set x := z.re + (i : ℕ) with hx
    have hy := z.im_pos
    rcases le_or_gt (1 / 2) z.im with hbig | hsmall
    · refine Or.inl (Or.inl ⟨shift ((i : ℕ) : ℝ) • z, ⟨?_, ?_⟩, ?_⟩)
      · rw [← coe_re, coe_shift_smul]; simp [abs_le]; constructor <;> linarith
      · rw [← coe_im, coe_shift_smul]; simpa using hbig
      · exact UpperHalfPlane.ext (by simp [coe_shift_smul])
    rcases le_or_gt x (1 / 2) with hl | hr
    · refine Or.inl (Or.inr ⟨turn • shift ((i : ℕ) : ℝ) • z, half_mem _ ?_ ?_ ?_ ?_, ?_⟩)
      all_goals simp only [← coe_re, ← coe_im, coe_shift_smul]
      any_goals simp
      any_goals exact UpperHalfPlane.ext (by
        simp [mul_smul, coe_shift_smul, coe_turn_smul]; try ring)
      any_goals linarith
      rw [abs_of_nonneg (show 0 ≤ z.re + ((i : ℕ) : ℝ) from h0)]
      nlinarith
    · refine Or.inr ⟨turn • shift (((i : ℕ) : ℝ) - 1) • z, half_mem _ ?_ ?_ ?_ ?_, ?_⟩
      all_goals simp only [← coe_re, ← coe_im, coe_shift_smul]
      any_goals simp
      any_goals exact UpperHalfPlane.ext (by
        simp [mul_smul, coe_shift_smul, coe_turn_smul]; try ring)
      any_goals linarith
      rw [abs_of_nonpos (show z.re + (((i : ℕ) : ℝ) - 1) ≤ 0 by linarith)]
      nlinarith
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩) <;>
    refine (measure_mono (key _)).trans_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hK _, hK _⟩),
        hK _⟩))

/-- The two tiles cover the sphere with three punctures. -/
theorem image_tiles : sphereProj '' (sphereTile 0 ∪ sphereTile 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨z, rfl⟩ := isQuotientMap_sphereProjFun.surjective y
  obtain ⟨γ, i, h⟩ := exists_smul_mem_sphereTile z
  refine ⟨γ • z, ?_, sphereProjFun_smul γ z⟩
  fin_cases i
  · exact Or.inl h
  · exact Or.inr h

/-- An example: the sphere with three punctures, uniformised by the level two group, is a
hyperbolic surface of finite area. -/
theorem isFiniteAreaUniformization_sphereProj :
    IsFiniteAreaUniformization (sphereProj : ℍ → IdealRealization sphereSide) :=
  ⟨⟨_, isUniformization_sphereProj⟩, _, image_tiles, volume_tiles⟩

/-- An example: the plane without two points is a hyperbolic surface of finite area. -/
theorem isFiniteAreaUniformization_planeProj :
    IsFiniteAreaUniformization (planeProj : ℍ → twicePuncturedPlane) :=
  isFiniteAreaUniformization_sphereProj_comp spherePlaneHomeo
where
  /-- A homeomorphism onto another space keeps the finite area. -/
  isFiniteAreaUniformization_sphereProj_comp
      (h : IdealRealization sphereSide ≃ₜ twicePuncturedPlane) :
      IsFiniteAreaUniformization (fun z => h (sphereProj z)) := by
    obtain ⟨hd, hq, hl, hf⟩ := isUniformization_sphereProj
    refine ⟨⟨_, hd, h.isQuotientMap.comp hq, h.isLocalHomeomorph.comp hl, fun z w =>
      h.injective.eq_iff.trans (hf z w)⟩, _, ?_, volume_tiles⟩
    rw [← Set.image_image h sphereProj, image_tiles, Set.image_univ, h.surjective.range_eq]

/-- The Teichmüller space of the plane without two points has a point. -/
theorem nonempty_finiteAreaSpace : Nonempty (FiniteAreaSpace twicePuncturedPlane) :=
  ⟨FiniteAreaSpace.mk _ isFiniteAreaUniformization_planeProj⟩

/-- The hyperbolic plane is complete and hyperbolic, but not of finite area. -/
theorem not_isFiniteAreaUniformization_id : ¬ IsFiniteAreaUniformization (id : ℍ → ℍ) := by
  rintro ⟨-, D, hD, hv⟩
  rw [Set.image_id] at hD
  subst hD
  set S : Set ℂ := Complex.im ⁻¹' Set.Ioo 1 2 with hS'
  have hSm : MeasurableSet S := measurableSet_Ioo.preimage Complex.measurable_im
  have hS : S ⊆ Set.range UpperHalfPlane.coe := fun w hw =>
    ⟨⟨w, lt_trans one_pos hw.1⟩, rfl⟩
  have hSvol : volume S = ⊤ := by
    have : S = Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioo 1 2) := by
      ext w; simp [S, Complex.measurableEquivRealProd]
    rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_univ, Real.volume_Ioo]
    norm_num
  have hle := measure_mono (μ := (volume : Measure ℍ))
    (Set.subset_univ (UpperHalfPlane.coe ⁻¹' S))
  rw [UpperHalfPlane.volume_eq_lintegral, Set.image_preimage_eq_of_subset hS] at hle
  have hlow : ∫⁻ _ in S, (4⁻¹ : ENNReal) ≤ ∫⁻ z in S, ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) := by
    refine setLIntegral_mono' hSm fun z hz => ?_
    have h1 : (0 : ℝ) < z.im := lt_trans one_pos hz.1
    have h4 : ((4 : NNReal))⁻¹ ≤ (1 / ‖z.im‖₊) ^ 2 := by
      rw [← NNReal.coe_le_coe]
      simp only [NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_pow,
        coe_nnnorm, Real.norm_eq_abs, abs_of_pos h1, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (by nlinarith [hz.2])
    calc (4⁻¹ : ENNReal) = ((4⁻¹ : NNReal) : ENNReal) := by simp
      _ ≤ _ := ENNReal.coe_le_coe.2 h4
  rw [setLIntegral_const, hSvol, ENNReal.mul_top (by norm_num)] at hlow
  exact hv.ne (top_le_iff.1 (hlow.trans hle))

/-- The hyperbolic area is Mathlib's invariant measure on the upper half-plane. -/
theorem hyperbolicArea_eq_volume : hyperbolicArea = (volume : Measure ℍ) := rfl

/-- It is the integral of `dx dy / y²`. -/
theorem hyperbolicArea_apply (D : Set ℍ) :
    hyperbolicArea D = ∫⁻ z : ℂ in (↑) '' D, ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) :=
  UpperHalfPlane.volume_eq_lintegral D

/-- The hyperbolic area is invariant under Möbius transformations. -/
theorem hyperbolicArea_smul :
    ∀ (g : SL(2, ℝ)) (K : Set ℍ), hyperbolicArea ((fun z : ℍ => g • z) '' K) = hyperbolicArea K :=
  fun g K => volume_smul_set g K

/-- A cusp region of width `w` above height `h` has area `w / h`. -/
theorem hyperbolicArea_cuspRegion {w h : ℝ} (hh : 0 < h) :
    hyperbolicArea {z : ℍ | z.re ∈ Set.Icc 0 w ∧ h < z.im} = ENNReal.ofReal (w / h) := by
  change volume _ = _
  rw [UpperHalfPlane.volume_eq_lintegral]
  have himg : ((↑) : ℍ → ℂ) '' {z : ℍ | z.re ∈ Set.Icc 0 w ∧ h < z.im} =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc 0 w ×ˢ Set.Ioi h) := by
    ext u
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun hu => ⟨⟨u, hh.trans hu.2⟩, hu, rfl⟩⟩
  rw [himg]
  have e := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
    (measurableSet_Icc.prod measurableSet_Ioi : MeasurableSet (Set.Icc (0 : ℝ) w ×ˢ Set.Ioi h))
    (f := fun q : ℝ × ℝ => ((((1 / ‖q.2‖₊) ^ 2 : NNReal)) : ENNReal)) (by fun_prop)
  refine e.trans ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  have hi : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Set.Ioi h) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hh
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi h)] fun y : ℝ => y ^ (-2 : ℝ) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : h < y) =>
      Real.rpow_nonneg (hh.trans hy).le _
  have hint : ∫⁻ y in Set.Ioi h, ((((1 / ‖y‖₊) ^ 2 : NNReal)) : ENNReal) =
      ENNReal.ofReal (∫ y in Set.Ioi h, y ^ (-2 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : h < y) => ?_
    have hy0 : (0 : ℝ) < y := hh.trans hy
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp [Real.rpow_neg hy0.le, abs_of_pos hy0]
  rw [hint, integral_Ioi_rpow_of_lt (by norm_num) hh, ← ENNReal.ofReal_mul (by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; field_simp; norm_num)]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

/-- The region `0 ≤ x ≤ 1`, `y > 1` has area `1`. -/
theorem hyperbolicArea_unitRegion :
    hyperbolicArea {z : ℍ | z.re ∈ Set.Icc 0 1 ∧ 1 < z.im} = 1 := by
  simpa using hyperbolicArea_cuspRegion one_pos (w := 1)

/-- Finite area does not depend on the coordinate on the hyperbolic plane: composing a
uniformisation with any Möbius transformation keeps it one of finite area. -/
theorem isFiniteAreaUniformization_comp_smul {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) (g : SL(2, ℝ)) :
    IsFiniteAreaUniformization fun z => p (g • z) := by
  obtain ⟨⟨Δ, hΔ⟩, D, hD, hv⟩ := hp
  refine ⟨⟨_, Hyperbolic.AnnulusDegeneration.isUniformization_comp_smul hΔ g⟩,
    (fun z : ℍ => g⁻¹ • z) '' D, ?_, (hyperbolicArea_smul g⁻¹ D).trans_lt hv⟩
  rw [Set.image_image, ← hD]
  exact Set.image_congr fun z _ => congrArg p (smul_inv_smul g z)

/-- The modular curve is a quotient of finite area, but it has cone points, so its projection is
no uniformisation. -/
theorem not_isFiniteAreaUniformization_modular :
    ¬ IsFiniteAreaUniformization
      (Quotient.mk (MulAction.orbitRel SL(2, ℤ) ℍ) :
        ℍ → Quotient (MulAction.orbitRel SL(2, ℤ) ℍ)) := by
  rintro ⟨⟨Δ, -, -, hl, -⟩, -⟩
  obtain ⟨U, hU, hI, hinj⟩ := hl.isLocallyInjective UpperHalfPlane.I
  obtain ⟨V, hV, hVU⟩ : ∃ V ∈ 𝓝 UpperHalfPlane.I,
      ∀ u ∈ V, u ∈ U ∧ ModularGroup.S • u ∈ U := by
    refine ⟨U ∩ (fun u => ModularGroup.S • u) ⁻¹' U,
      Filter.inter_mem (hU.mem_nhds hI) ((show Continuous fun u : ℍ => ModularGroup.S • u from
        continuous_const_smul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S :
          SL(2, ℝ))).continuousAt.preimage_mem_nhds
        (hU.mem_nhds ?_)), fun u hu => hu⟩
    rwa [show ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I by
      rw [UpperHalfPlane.modular_S_smul]; ext; simp]
  obtain ⟨Y, hY, hY'⟩ : ∃ Y : {y : ℝ // 0 < y}, (Y : ℝ) ≠ 1 ∧
      UpperHalfPlane.mk ⟨0, Y⟩ Y.2 ∈ V := by
    have hc : ContinuousAt (fun t : ℝ => UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t)) 0 := by
      refine (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_).continuousAt
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk Real.continuous_exp)
    have h0 : UpperHalfPlane.mk ⟨0, Real.exp 0⟩ (Real.exp_pos 0) = UpperHalfPlane.I := by
      ext; apply Complex.ext <;> simp
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (h0.symm ▸ hV))
    refine ⟨⟨Real.exp (η / 2), Real.exp_pos _⟩, fun e => ?_, hball ?_⟩
    · have := (Real.exp_eq_one_iff _).1 e
      linarith
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
      linarith
  obtain ⟨ha, hb⟩ := hVU _ hY'
  have he : Quotient.mk (MulAction.orbitRel SL(2, ℤ) ℍ) (ModularGroup.S • UpperHalfPlane.mk ⟨0, (Y : ℝ)⟩ Y.2) =
      Quotient.mk (MulAction.orbitRel SL(2, ℤ) ℍ) (UpperHalfPlane.mk ⟨0, (Y : ℝ)⟩ Y.2) := Quotient.sound ⟨ModularGroup.S, rfl⟩
  have := congrArg (fun z : ℍ => (z : ℂ).im) (hinj hb ha he)
  rw [UpperHalfPlane.modular_S_smul] at this
  simp [Complex.normSq_apply] at this
  field_simp at this
  rw [div_eq_iff Y.2.ne'] at this
  exact hY (by nlinarith [Y.2])

/-- A surface of finite area need not be compact: the plane without two points is not covered by
a compact piece of the hyperbolic plane. -/
theorem exists_isFiniteAreaUniformization_not_isCompact :
    ∃ (S : Type) (_ : TopologicalSpace S) (p : ℍ → S), IsFiniteAreaUniformization p ∧
      ∀ D : Set ℍ, p '' D = Set.univ → ¬ IsCompact D := by
  refine ⟨_, _, _, isFiniteAreaUniformization_planeProj, fun D hD hc => ?_⟩
  obtain ⟨⟨Δ, -, -, hl, -⟩, -⟩ := isFiniteAreaUniformization_planeProj
  have hK := hc.image hl.continuous
  rw [hD] at hK
  have := isCompact_univ_iff.1 hK
  have hb := (isCompact_iff_compactSpace.2 this).isBounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hb
  have hm : ((|R| + 2 : ℝ) : ℂ) ∈ twicePuncturedPlane := mem_twicePuncturedPlane.2
    ⟨by exact_mod_cast (by positivity : (|R| + 2 : ℝ) ≠ 0), fun h => by
      have : |R| + 2 = 1 := by exact_mod_cast h
      linarith [abs_nonneg R]⟩
  have h := hR hm
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  linarith [le_abs_self R]

/-- **A complete surface of infinite area**: the annulus `ℍ / ⟨z ↦ exp (2π) z⟩` is hyperbolic
and carries no metric of finite area, although the half annulus that covers it is Euclidean
bounded: the rectangle `1 < x < 2`, `0 < y < 1` injects into it and has infinite area. -/
theorem not_isFiniteAreaUniformization_annulus :
    ¬ IsFiniteAreaUniformization (Hyperbolic.AnnulusDegeneration.annulus 0) := by
  rintro ⟨-, D, hD, hv⟩
  have hD' : Hyperbolic.AnnulusDegeneration.annulus 0 '' toMeasurable volume D = Set.univ :=
    Set.eq_univ_of_subset (Set.image_mono (subset_toMeasurable _ _)) hD
  have hinj : Set.InjOn (Hyperbolic.AnnulusDegeneration.annulus 0)
      {z : ℍ | z.re ∈ Set.Ioo 1 2 ∧ z.im < 1} := by
    intro z hz w hw h
    obtain ⟨m, hm, e⟩ :=
      ((Hyperbolic.AnnulusDegeneration.isUniformization_annulus 0).2.2.2 z w).1 h
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hm
    simp only [Nat.cast_zero, zero_add, div_one] at e
    have hre : w.re = Real.exp (2 * (k * Real.pi)) * z.re := by
      rw [← e, dil_zpow, ← coe_re, dil_smul_coe, Complex.re_ofReal_mul, coe_re]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : Real.exp (2 * (k * Real.pi)) ≤ 1 / 2 := by
        rw [show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
        exact Real.exp_le_exp.2 (by nlinarith [Real.two_le_pi, Real.log_two_lt_d9])
      nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
    · simpa using e
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : 2 ≤ Real.exp (2 * (k * Real.pi)) :=
        le_trans (by nlinarith [Real.two_le_pi]) (Real.add_one_le_exp _)
      nlinarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
  have h := (Hyperbolic.AnnulusDegeneration.isUniformization_annulus 0).volume_le
    (measurableSet_toMeasurable _ _) hD' (measurableSet_rectangle 1 2 1) hinj
  rw [volume_rectangle_eq_top (by norm_num) one_pos, top_le_iff, measure_toMeasurable] at h
  exact hv.ne h

/-- A constant map carries no metric at all. -/
theorem not_isFiniteAreaUniformization_const :
    ¬ IsFiniteAreaUniformization (fun _ : ℍ => ()) := by
  rintro ⟨⟨Δ, -, -, hloc, -⟩, -⟩
  obtain ⟨U, hU, hI, hinj⟩ := hloc.isLocallyInjective UpperHalfPlane.I
  obtain ⟨u, hu, hne⟩ := exists_ne_mem_nhds UpperHalfPlane.I U (hU.mem_nhds hI)
  exact hne (hinj hu hI rfl)

variable {S : Type*} [TopologicalSpace S]

/-- Projections that differ by an isometry of the hyperbolic plane give one point. -/
theorem mk_comp_isometry {p : ℍ → S} (g : ℍ ≃ᵢ ℍ) (hp : IsFiniteAreaUniformization p)
    (hpg : IsFiniteAreaUniformization (p ∘ g)) :
    FiniteAreaSpace.mk (p ∘ g) hpg = FiniteAreaSpace.mk p hp :=
  Quot.sound ⟨Homeomorph.refl S, g,
    ⟨ContinuousMap.HomotopyWith.refl _ (Homeomorph.refl S).isHomeomorph⟩, rfl⟩

/-- Metrics that differ by a homeomorphism isotopic to the identity give one point. -/
theorem mk_homeomorph_comp {p : ℍ → S} (h : S ≃ₜ S) (hh : h.IsotopicB (Homeomorph.refl S))
    (hp : IsFiniteAreaUniformization p) :
    FiniteAreaSpace.mk (h ∘ p) (hp.homeomorph_comp h) = FiniteAreaSpace.mk p hp :=
  (Quot.sound ⟨h, IsometryEquiv.refl ℍ, hh, rfl⟩).symm

/-- A homeomorphism sends the class of `p` to the class of the metric pushed forward. -/
theorem map_mk (h : S ≃ₜ S) {p : ℍ → S} (hp : IsFiniteAreaUniformization p) :
    FiniteAreaSpace.map h (FiniteAreaSpace.mk p hp) =
      FiniteAreaSpace.mk (h ∘ p) (hp.homeomorph_comp h) := rfl

/-- Homeomorphisms act: the identity by the identity and composites by composites. -/
theorem map_refl_trans (h h' : S ≃ₜ S) (x : FiniteAreaSpace S) :
    FiniteAreaSpace.map (Homeomorph.refl S) x = x ∧
      FiniteAreaSpace.map (h.trans h') x = FiniteAreaSpace.map h' (FiniteAreaSpace.map h x) := by
  induction x using Quot.ind with | mk p => exact ⟨rfl, rfl⟩

/-- A homeomorphism isotopic to the identity acts trivially. -/
theorem map_eq_self (h : S ≃ₜ S) (hh : h.IsotopicB (Homeomorph.refl S)) (x : FiniteAreaSpace S) :
    FiniteAreaSpace.map h x = x := by
  induction x using Quot.ind with | mk p => exact mk_homeomorph_comp h hh p.2

/-- The straightened lengths depend only on the point of the Teichmüller space. -/
theorem straightenedLengths_congr {p q : {p : ℍ → S // IsFiniteAreaUniformization p}}
    (hpq : Quot.mk (IsotopicMetrics (S := S)) p = Quot.mk _ q) (c : C(Circle, S)) :
    FiniteAreaSpace.straightenedLengths p.1 c = FiniteAreaSpace.straightenedLengths q.1 c := by
  have key : ∀ p q, IsotopicMetrics (S := S) p q →
      FiniteAreaSpace.straightenedLengths p.1 c = FiniteAreaSpace.straightenedLengths q.1 c := by
    rintro p q ⟨h, g, hh, e⟩
    have hc : ((h : C(S, S)).comp c).Homotopic c :=
      ContinuousMap.Homotopic.comp
        (show (h : C(S, S)).Homotopic (ContinuousMap.id S) from hh.map fun F => F.toHomotopy)
        (ContinuousMap.Homotopic.refl c)
    ext r
    constructor
    · rintro ⟨c', l, hl, hp, rfl⟩
      refine ⟨(h : C(S, S)).comp c', ⟨fun s => g (l s), g.continuous.comp l.continuous⟩,
        ((ContinuousMap.Homotopic.refl _).comp hl).trans hc, fun s => ?_, ?_⟩
      · exact (congrFun e (l s)).symm.trans (congrArg h (hp s))
      · exact (g.isometry.dist_eq _ _).symm
    · rintro ⟨c', l, hl, hq, rfl⟩
      refine ⟨(h.symm : C(S, S)).comp c', ⟨fun s => g.symm (l s),
        g.symm.continuous.comp l.continuous⟩, ?_, fun s => ?_,
        (g.symm.isometry.dist_eq _ _).symm⟩
      · refine ((ContinuousMap.Homotopic.refl _).comp (hl.trans hc.symm)).trans ?_
        rw [show (h.symm : C(S, S)).comp ((h : C(S, S)).comp c) = c from
          ContinuousMap.ext fun x => h.symm_apply_apply _]
      · refine h.injective ((congrFun e _).trans ?_)
        simp [hq s]
  have hgen := Quot.eqvGen_exact hpq
  clear hpq
  induction hgen with
  | rel a b hab => exact key a b hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The length at the class of `p` is the infimum over the lifts to the covering by `p`. -/
theorem lengthFunction_mk {p : ℍ → S} (hp : IsFiniteAreaUniformization p) (c : C(Circle, S)) :
    FiniteAreaSpace.lengthFunction c (FiniteAreaSpace.mk p hp) =
      sInf (FiniteAreaSpace.straightenedLengths p c) := by
  unfold FiniteAreaSpace.lengthFunction
  congr 1
  ext r
  constructor
  · rintro ⟨q, hq, e, hr⟩
    rwa [straightenedLengths_congr (p := ⟨q, hq⟩) (q := ⟨p, hp⟩) e c] at hr
  · exact fun hr => ⟨p, hp, rfl, hr⟩

/-- A constant loop has length zero. -/
theorem lengthFunction_const {p : ℍ → S} (hp : IsFiniteAreaUniformization p) (z : ℍ) :
    FiniteAreaSpace.lengthFunction (ContinuousMap.const _ (p z)) (FiniteAreaSpace.mk p hp) = 0 := by
  rw [lengthFunction_mk hp]
  have h0 : (0 : ℝ) ∈ FiniteAreaSpace.straightenedLengths p (ContinuousMap.const _ (p z)) :=
    ⟨_, ContinuousMap.const ℝ z, .refl _, fun _ => rfl, (dist_self z).symm⟩
  refine le_antisymm (csInf_le ⟨0, ?_⟩ h0) (le_csInf ⟨0, h0⟩ ?_) <;>
    (rintro _ ⟨-, -, -, -, rfl⟩; exact dist_nonneg)

/-- An example: the projection after the translation by `1`, which is no covering transformation,
gives the same point as the projection. -/
theorem exists_mk_comp_translate :
    ∃ (hp : IsFiniteAreaUniformization (planeProj : ℍ → twicePuncturedPlane))
      (hpg : IsFiniteAreaUniformization
        ((planeProj : ℍ → twicePuncturedPlane) ∘ IsometryEquiv.constSMul (trans 1))),
      FiniteAreaSpace.mk _ hpg = FiniteAreaSpace.mk _ hp := by
  have hp := isFiniteAreaUniformization_planeProj
  refine ⟨hp, ⟨?_, ?_⟩, mk_comp_isometry _ hp _⟩
  · obtain ⟨Δ, hΔ⟩ := hp.1
    exact ⟨_, Hyperbolic.AnnulusDegeneration.isUniformization_comp_smul hΔ (trans 1)⟩
  · obtain ⟨D, hD, hv⟩ := hp.2
    refine ⟨(fun z : ℍ => (trans 1)⁻¹ • z) '' D, ?_, (volume_smul_set _ D).trans_lt hv⟩
    rw [Set.image_image, ← hD]
    exact Set.image_congr fun z _ => congrArg planeProj (smul_inv_smul (trans 1) z)

/-- A value: a closed curve of the plane without two points lifts to a path between a point and
its image under `!![5, 2; 2, 1]`, of trace `6`, and has length `2 arcosh 3`. -/
theorem exists_lengthFunction_eq :
    ∃ (hp : IsFiniteAreaUniformization (planeProj : ℍ → twicePuncturedPlane))
      (c : C(Circle, twicePuncturedPlane)),
      FiniteAreaSpace.lengthFunction c (FiniteAreaSpace.mk _ hp) = 2 * Real.arcosh 3 := by
  have hm : (⟨!![5, 2; 2, 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ)) ∈ FareySet.Modular.sanov :=
    FareySet.Modular.mem_sanov.2 (by norm_num)
  obtain ⟨c₀, l, hl, h⟩ := isQuotientCoveringMap_sphereProjFun.exists_closedCurve ⟨_, hm⟩
  obtain ⟨hd, hq, hloc, hf⟩ := isUniformization_sphereProj
  have hΔ : IsUniformization _ (planeProj : ℍ → twicePuncturedPlane) :=
    ⟨hd, spherePlaneHomeo.isQuotientMap.comp hq, spherePlaneHomeo.isLocalHomeomorph.comp hloc,
      fun z w => spherePlaneHomeo.injective.eq_iff.trans (hf z w)⟩
  refine ⟨isFiniteAreaUniformization_planeProj,
    (spherePlaneHomeo : C(_, twicePuncturedPlane)).comp c₀, ?_⟩
  rw [FiniteAreaSpace.lengthFunction_mk hΔ _
    (fun s => congrArg spherePlaneHomeo (hl s)) ⟨_, hm, rfl⟩ h]
  show 2 * Real.arcosh (max 1 (|((5 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)| / 2)) = _
  norm_num

/-! ### The values of the length function -/

/-- Near every point a uniformisation of finite area is a homeomorphism: there are no cone
points, so orbifolds such as the modular curve are excluded. -/
theorem isLocalHomeomorph_of_isFiniteAreaUniformization :
    ∀ (S : Type) [TopologicalSpace S] (p : ℍ → S),
      IsFiniteAreaUniformization p → IsLocalHomeomorph p :=
  fun _ _ _ ⟨⟨_, _, _, hl, _⟩, _⟩ => hl

/-- A uniformisation of finite area is a covering map. -/
theorem isCoveringMap {p : ℍ → S} (hp : IsFiniteAreaUniformization p) : IsCoveringMap p := by
  obtain ⟨⟨Δ, -, hq, hl, hf⟩, -⟩ := hp
  set f : Δ →* Equiv.Perm ℍ := MulAction.toPermHom Δ ℍ
  have hfib : ∀ z w : ℍ, p z = p w ↔ ∃ g : f.range, g • w = z := by
    refine fun z w => ⟨fun h => ?_, ?_⟩
    · obtain ⟨g, hg, e⟩ := (hf w z).1 h.symm
      exact ⟨⟨f ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩, e⟩
    · rintro ⟨⟨_, g, rfl⟩, rfl⟩
      exact ((hf w (g.1 • w)).2 ⟨g.1, g.2, rfl⟩).symm
  refine (show IsQuotientCoveringMap p f.range from
    { toIsQuotientMap := hq, continuous_const_smul := ?_, apply_eq_iff_mem_orbit := @fun z w => ?_,
      disjoint := fun z => ?_ }).isCoveringMap
  · rintro ⟨_, g, rfl⟩
    exact continuous_const_smul (g.1 : SL(2, ℝ))
  · exact hfib z w
  · obtain ⟨U, hU, hz, hinj⟩ := hl.isLocallyInjective z
    refine ⟨U, hU.mem_nhds hz, ?_⟩
    rintro ⟨_, g, rfl⟩ ⟨_, ⟨u, hu, rfl⟩, hgu⟩
    have hinv : ∀ x, p (g.1 • x) = p x := fun x => ((hf x (g.1 • x)).2 ⟨g.1, g.2, rfl⟩).symm
    have hfix : g.1 • u = u := hinj hgu hu (hinv u)
    refine Subtype.ext (Equiv.ext fun x => ?_)
    rcases sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hl g.1 hinv u hfix with h | h
    · exact (congrArg (fun γ : SL(2, ℝ) => γ • x) h).trans (one_smul _ x)
    · exact (congrArg (fun γ : SL(2, ℝ) => γ • x) h).trans (neg_one_smul_eq x)

/-- The lifts of the closed curves in one class are carried along by conjugates of one covering
transformation `D`. -/
theorem exists_conj_of_homotopic {p : ℍ → S} (hp : IsFiniteAreaUniformization p) (D : SL(2, ℝ))
    (hD : ∀ z, p (D • z) = p z) {c c' : C(Circle, S)} (hc : c'.Homotopic c) (l₀ : C(ℝ, ℍ))
    (hl₀ : ∀ s : ℝ, p (l₀ s) = c (Circle.exp (2 * Real.pi * s))) (hstep : l₀ 1 = D • l₀ 0)
    (l : C(ℝ, ℍ)) (hl : ∀ s : ℝ, p (l s) = c' (Circle.exp (2 * Real.pi * s))) :
    ∃ ε : SL(2, ℝ), l 1 = ε • D • ε⁻¹ • l 0 := by
  have cov := isCoveringMap hp
  obtain ⟨⟨Δ, -, -, -, hf⟩, -⟩ := hp
  obtain ⟨H⟩ := hc
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (A := ℝ × ℝ) ⟨fun q => H (Set.projIcc 0 1 zero_le_one q.2,
      Circle.exp (2 * Real.pi * q.1)), by fun_prop⟩ (0, 1) (l₀ 0)
    (by simp [hl₀ 0])
  have hLp : ∀ q : ℝ × ℝ, p (L q) =
      H (Set.projIcc 0 1 zero_le_one q.2, Circle.exp (2 * Real.pi * q.1)) := congrFun hL
  have hb : (fun s => L (s, 1)) = l₀ := by
    refine cov.eq_of_comp_eq (by fun_prop) l₀.continuous ?_ 0 hL0
    exact funext fun s => by simp [hLp, hl₀]
  have hD' : (fun q : ℝ × ℝ => L (q.1 + 1, q.2)) = fun q => D • L q := by
    refine cov.eq_of_comp_eq (by fun_prop) ((continuous_const_smul D).comp L.continuous) ?_
      (0, 1) ?_
    · refine funext fun q => ?_
      simp only [Function.comp_apply, hD, hLp]
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · have h1 := congrFun hb 1
      have h0 := congrFun hb 0
      simp only [zero_add] at h1 ⊢
      rw [h1, h0, hstep]
  obtain ⟨ε, hε, heq⟩ := (hf (L (0, 0)) (l 0)).1 (by simp [hLp, hl])
  have ha : (fun s => ε • L (s, 0)) = l := by
    refine cov.eq_of_comp_eq ((continuous_const_smul ε).comp (by fun_prop)) l.continuous ?_ 0 heq
    refine funext fun s => ?_
    have : p (ε • L (s, 0)) = p (L (s, 0)) :=
      ((hf (L (s, 0)) (ε • L (s, 0))).2 ⟨ε, hε, rfl⟩).symm
    simp [this, hLp, hl]
  refine ⟨ε, ?_⟩
  rw [← congrFun ha 1, ← congrFun ha 0, inv_smul_smul]
  exact congrArg (ε • ·) (by simpa using congrFun hD' (0, 0))

/-- The length of a closed curve around the dilation `z ↦ e²ᵗ z`, `t ≠ 0`, of the covering group
is `2|t|`: the infimum, not the supremum, and the length of the geodesic. -/
theorem lengthFunction_dil {p : ℍ → S} (hp : IsFiniteAreaUniformization p) (t : ℝ)
    (hD : ∀ z, p (dil t • z) = p z) (c : C(Circle, S)) (l₀ : C(ℝ, ℍ))
    (hl₀ : ∀ s : ℝ, p (l₀ s) = c (Circle.exp (2 * Real.pi * s)))
    (hre : ∀ s, (l₀ s).re = 0) (hstep : l₀ 1 = dil t • l₀ 0) :
    FiniteAreaSpace.lengthFunction c (FiniteAreaSpace.mk p hp) = |2 * t| := by
  have him : ∀ z : ℍ, Real.log (dil t • z).im = 2 * t + Real.log z.im := fun z => by
    rw [← coe_im, dil_smul_coe, Complex.im_ofReal_mul, coe_im,
      Real.log_mul (Real.exp_ne_zero _) z.im_ne_zero, Real.log_exp]
  have hd : ∀ z : ℍ, |2 * t| ≤ dist z (dil t • z) := fun z => by
    refine le_trans (le_of_eq ?_) (dist_log_im_le z (dil t • z))
    rw [Real.dist_eq, him, abs_sub_comm]
    ring_nf
  rw [lengthFunction_mk hp]
  have hmem : |2 * t| ∈ FiniteAreaSpace.straightenedLengths p c := by
    refine ⟨c, l₀, .refl c, hl₀, ?_⟩
    rw [hstep, dist_of_re_eq, Real.dist_eq, him, abs_sub_comm]
    · ring_nf
    · rw [← coe_re (dil t • l₀ 0), dil_smul_coe]
      simp [hre 0, Complex.exp_im]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_)
  · rintro _ ⟨-, -, -, -, rfl⟩
    exact dist_nonneg
  · rintro _ ⟨c', l, hc, hl, rfl⟩
    obtain ⟨ε, hε⟩ := exists_conj_of_homotopic hp (dil t) hD hc l₀ hl₀ hstep l hl
    calc |2 * t| ≤ dist (ε⁻¹ • l 0) (dil t • ε⁻¹ • l 0) := hd _
      _ = dist (l 0) (l 1) := by rw [← dist_smul ε, smul_inv_smul, ← hε]

/-- The length of a curve around a cusp, the loop of a translation of the covering group, is
zero. -/
theorem lengthFunction_trans {p : ℍ → S} (hp : IsFiniteAreaUniformization p) (b : ℝ)
    (c : C(Circle, S))
    (hc : ∀ (y : ℝ), 1 ≤ y → ∃ c' : C(Circle, S), c'.Homotopic c ∧ ∃ l : C(ℝ, ℍ),
      (∀ s : ℝ, p (l s) = c' (Circle.exp (2 * Real.pi * s))) ∧ (l 0).im = y ∧
        l 1 = trans b • l 0) :
    FiniteAreaSpace.lengthFunction c (FiniteAreaSpace.mk p hp) = 0 := by
  rw [lengthFunction_mk hp]
  refine le_antisymm ?_ (Real.sInf_nonneg (by rintro _ ⟨-, -, -, -, rfl⟩; exact dist_nonneg))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c', hcc, l, hl, hy, h1⟩ := hc (max 1 ((|b| + 1) / ε)) (le_max_left _ _)
  have hb : BddBelow (FiniteAreaSpace.straightenedLengths p c) :=
    ⟨0, by rintro _ ⟨-, -, -, -, rfl⟩; exact dist_nonneg⟩
  have hm : dist (l 0) (l 1) ∈ FiniteAreaSpace.straightenedLengths p c := ⟨c', l, hcc, hl, rfl⟩
  refine (csInf_le hb hm).trans ?_
  refine (dist_le_dist_coe_div_sqrt _ _).trans ?_
  rw [h1, trans_smul_coe, zero_add]
  have him : (trans b • l 0).im = (l 0).im := by rw [← coe_im, trans_smul_coe]; simp
  rw [him, Real.sqrt_mul_self (l 0).im_pos.le, Complex.dist_eq, sub_add_cancel_left, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, hy, div_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have := mul_le_mul_of_nonneg_left (le_max_right 1 ((|b| + 1) / ε)) hε.le
  rw [mul_div_cancel₀ _ hε.ne'] at this
  linarith

/-! ### The once-punctured torus -/

/-- The inclusion of the once-punctured torus in the torus. -/
abbrev torusIncl : Surface.puncturedTorus → Circle × Circle :=
  Subtype.val

/-- The once-punctured torus is a torus without one point. -/
theorem isPuncturedSurface_torusIncl : Surface.IsPuncturedSurface torusIncl 1 1 := by
  have hrange : (Set.range torusIncl)ᶜ = {1} := by
    ext z
    simp [torusIncl, Surface.puncturedTorus]
  exact ⟨Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard,
    Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
    by rw [hrange]; exact Set.finite_singleton _, by rw [hrange, Set.ncard_singleton]⟩

/-- The homeomorphism of order three of the torus, `(z, w) ↦ (w⁻¹, z w⁻¹)`. -/
def torusTurn : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.2⁻¹, p.1 * p.2⁻¹)
  invFun p := (p.2 * p.1⁻¹, p.1⁻¹)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_snd.inv.prodMk (continuous_fst.mul continuous_snd.inv)
  continuous_invFun := (continuous_snd.mul continuous_fst.inv).prodMk continuous_fst.inv

/-- The same homeomorphism of the torus without `(1, 1)`. -/
def turnHomeomorph : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus :=
  torusTurn.subtype fun p => by
    show p ≠ 1 ↔ torusTurn p ≠ 1
    rw [not_iff_not, Prod.ext_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      simp [torusTurn, h1, h2]
    · rintro ⟨h1, h2⟩
      have h1' : p.2 = 1 := inv_eq_one.1 h1
      exact ⟨by simpa [torusTurn, h1'] using h2, h1'⟩

/-- The turn sends the three arcs of the cut torus to one another cyclically. -/
theorem turn_image_edgeSet (e : Fin 3) :
    turnHomeomorph '' IdealTriangulation.puncturedTorus.edgeSet e =
      IdealTriangulation.puncturedTorus.edgeSet (e + 1) := by
  rw [turnHomeomorph.image_eq_preimage_symm]
  fin_cases e <;> ext ⟨⟨a, b⟩, _⟩ <;>
    simp [IdealTriangulation.puncturedTorus_edgeSet_zero,
      IdealTriangulation.puncturedTorus_edgeSet_one, IdealTriangulation.puncturedTorus_edgeSet_two,
      turnHomeomorph, torusTurn, mul_inv_eq_one, eq_comm]

/-- The turn and its inverse send some point to different points. -/
theorem exists_map_turn_ne :
    ∃ x : FiniteAreaSpace Surface.puncturedTorus, FiniteAreaSpace.map turnHomeomorph x ≠
      FiniteAreaSpace.map turnHomeomorph.symm x := by
  have hS := isPuncturedSurface_torusIncl
  obtain ⟨-, -, -, Φ, hΦ⟩ :=
    exists_homeomorph_lambdaLength hS IdealTriangulation.puncturedTorus
  let x := Φ.symm ![⟨1, one_pos⟩, ⟨3, three_pos⟩, ⟨2, two_pos⟩]
  refine ⟨x.forget, fun h => ?_⟩
  have : Subsingleton (Puncture torusIncl) := ⟨fun a b => Subtype.ext <| by
    have key : ∀ q : Puncture torusIncl, q.1 = 1 := fun q =>
      not_not.1 fun hq => q.2 ⟨⟨q.1, hq⟩, rfl⟩
    rw [key a, key b]⟩
  have hmap : DecoratedSpace.map turnHomeomorph x = DecoratedSpace.map turnHomeomorph.symm x :=
    DecoratedSpace.ext h (funext fun q => congrArg x.horocycleLength (Subsingleton.elim _ _))
  have h0 := DecoratedSpace.signedLength_map_image hS turnHomeomorph x
    (IdealTriangulation.puncturedTorus.edgeSet 0)
  have h2 := DecoratedSpace.signedLength_map_image hS turnHomeomorph.symm x
    (turnHomeomorph '' IdealTriangulation.puncturedTorus.edgeSet 1)
  rw [turn_image_edgeSet, hmap] at h0
  rw [← hmap, Set.image_image, funext turnHomeomorph.symm_apply_apply, Set.image_id',
    turn_image_edgeSet, hmap] at h2
  have e0 := hΦ x 0
  have e2 := hΦ x 2
  rw [Φ.apply_symm_apply] at e0 e2
  rw [← h0] at e0
  rw [← show (2 : Fin 3) = 1 + 1 from rfl] at h2
  rw [← h2] at e2
  have := e0.trans e2.symm
  simp at this

/-- Some homeomorphism moves some point: the space is not the moduli space. -/
theorem exists_map_ne_self :
    ∃ (S : Type) (_ : TopologicalSpace S) (h : S ≃ₜ S) (x : FiniteAreaSpace S),
      FiniteAreaSpace.map h x ≠ x := by
  obtain ⟨x, hx⟩ := exists_map_turn_ne
  by_contra hall
  push Not at hall
  exact hx ((hall _ _ turnHomeomorph x).trans (hall _ _ turnHomeomorph.symm x).symm)

/-- The action pushes the metric forward by `h`, not by its inverse. -/
theorem exists_map_mk_ne_symm :
    ∃ (S : Type) (_ : TopologicalSpace S) (h : S ≃ₜ S) (p : ℍ → S)
      (hp : IsFiniteAreaUniformization p), FiniteAreaSpace.map h (FiniteAreaSpace.mk p hp) ≠
        FiniteAreaSpace.mk (h.symm ∘ p) (hp.homeomorph_comp h.symm) := by
  obtain ⟨x, hx⟩ := exists_map_turn_ne
  induction x using Quot.ind with
  | mk p => exact ⟨_, _, turnHomeomorph, p.1, p.2, hx⟩

/-- A length varies along a continuous path. -/
theorem exists_path_length_ne :
    ∃ (c : C(Circle, Surface.puncturedTorus))
      (X : ℝ → FiniteAreaSpace Surface.puncturedTorus), Continuous X ∧
        FiniteAreaSpace.lengthFunction c (X 0) ≠ FiniteAreaSpace.lengthFunction c (X 1) := by
  obtain ⟨c, Y, m, ε, hε, hY⟩ := exists_lengthFunction_eq_sin
  obtain ⟨-, -, -, Φ, -⟩ :=
    exists_homeomorph_lambdaLength isPuncturedSurface_torusIncl IdealTriangulation.puncturedTorus
  let a := Φ ⟨Y 0, fun _ => ⟨1, one_pos⟩⟩
  let b := Φ ⟨Y (Real.pi / 2), fun _ => ⟨1, one_pos⟩⟩
  let v : ℝ → Fin 3 → {r : ℝ // 0 < r} := fun t e =>
    ⟨Real.exp ((1 - t) * Real.log (a e) + t * Real.log (b e)), Real.exp_pos _⟩
  refine ⟨c, fun t => (Φ.symm (v t)).forget, ?_, ?_⟩
  · have hf : Continuous fun x : DecoratedSpace torusIncl => (x.forget, x.horocycleLength) :=
      continuous_induced_dom
    exact (continuous_fst.comp hf).comp (Φ.symm.continuous.comp
      (continuous_pi fun e => Continuous.subtype_mk (by fun_prop) _))
  · have h0 : v 0 = a := funext fun e => Subtype.ext <| by simp [v, Real.exp_log (a e).2]
    have h1 : v 1 = b := funext fun e => Subtype.ext <| by simp [v, Real.exp_log (b e).2]
    simp only [h0, h1, a, b, Φ.symm_apply_apply, hY, Real.sin_zero, Real.sin_pi_div_two]
    intro h
    exact hε (by linarith)

/-! ### The topology -/

/-- **The topology is neither discrete nor indiscrete**: the Teichmüller space of the punctured
torus is connected, and some closed curve has a continuous length that takes two values. -/
theorem exists_continuous_lengthFunction_ne :
    PreconnectedSpace (FiniteAreaSpace Surface.puncturedTorus) ∧
      ∃ c : C(Circle, Surface.puncturedTorus), Continuous (FiniteAreaSpace.lengthFunction c) ∧
        ∃ x y, FiniteAreaSpace.lengthFunction c x ≠ FiniteAreaSpace.lengthFunction c y := by
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, -, Φ, -⟩ :=
      exists_homeomorph_lambdaLength isPuncturedSurface_torusIncl
        Surface.IdealTriangulation.puncturedTorus
    have hpair : IsInducing fun x : DecoratedSpace torusIncl => (x.forget, x.horocycleLength) := ⟨rfl⟩
    have hf : Continuous fun x : DecoratedSpace torusIncl => x.forget :=
      continuous_fst.comp hpair.continuous
    have hsurj : Function.Surjective fun v => (Φ.symm v).forget := fun z =>
      ⟨Φ ⟨z, fun _ => ⟨1, one_pos⟩⟩, by simp⟩
    have : PreconnectedSpace {r : ℝ // 0 < r} := Subtype.preconnectedSpace isPreconnected_Ioi
    exact hsurj.denseRange.preconnectedSpace (hf.comp Φ.symm.continuous)
  · obtain ⟨c, X, m, ε, hε, hX⟩ := exists_lengthFunction_eq_sin
    refine ⟨c, (continuous_apply c).comp (continuous_induced_dom (f := fun z (d : C(Circle, _)) =>
      FiniteAreaSpace.lengthFunction d z)), X 0, X (Real.pi / 2), fun h => hε ?_⟩
    simpa [hX] using h.symm

/-- The topology carried by the definition is that of the length functions. -/
theorem space_topology :
    (inferInstance : TopologicalSpace (FiniteAreaSpace S)) =
      .induced (fun x (c : C(Circle, S)) => FiniteAreaSpace.lengthFunction c x) inferInstance ∧
    (FiniteAreaSpace.space S).str = (inferInstance : TopologicalSpace (FiniteAreaSpace S)) :=
  ⟨rfl, rfl⟩

/-- **The space of the source**: for a triangulated surface of genus `g` with `n` punctures the
Teichmüller space is a connected Hausdorff space, and its product with the `n` horocycle lengths
is homeomorphic to `ℝ ^ (6g - 6 + 3n)`, as for an open ball of dimension `6g - 6 + 2n`. -/
theorem isHomeomorphic_euclidean {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) {F E : Type*}
    (T : Surface.IdealTriangulation S F E) :
    T2Space (FiniteAreaSpace S) ∧ ConnectedSpace (FiniteAreaSpace S) ∧
      Nonempty (FiniteAreaSpace S × (Puncture ι → {r : ℝ // 0 < r}) ≃ₜ
        (Fin (6 * g + 3 * n - 6) → ℝ)) := by
  obtain ⟨hfin, -, -, Φ, -⟩ := exists_homeomorph_lambdaLength hS T
  let R : {r : ℝ // 0 < r} ≃ₜ ℝ := Real.expOrderIso.toHomeomorph.symm
  have hcard : Nat.card E = 6 * g + 3 * n - 6 := by
    have := T.card_edges_add_six_of_isOfType hS.isOfType
    omega
  have hpair : IsInducing fun x : DecoratedSpace ι => (x.forget, x.horocycleLength) := ⟨rfl⟩
  let D : DecoratedSpace ι ≃ₜ FiniteAreaSpace S × (Puncture ι → {r : ℝ // 0 < r}) :=
    { toFun := fun x => (x.forget, x.horocycleLength)
      invFun := fun q => ⟨q.1, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := hpair.continuous
      continuous_invFun := hpair.continuous_iff.2 continuous_id }
  refine ⟨?_, ?_, ⟨(D.symm.trans Φ).trans ((Homeomorph.piCongrRight fun _ => R).trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) ((Finite.equivFin E).trans (finCongr hcard))))⟩⟩
  · exact T2Space.of_injective_continuous
      (f := fun x => Φ (D.symm (x, fun _ => ⟨1, one_pos⟩)))
      (fun x y h => congrArg (fun q => (D q).1) (Φ.injective h))
      (Φ.continuous.comp (D.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  · have : ConnectedSpace {r : ℝ // 0 < r} := R.symm.surjective.connectedSpace R.symm.continuous
    exact Function.Surjective.connectedSpace
      (f := fun v : E → {r : ℝ // 0 < r} => (Φ.symm v).forget)
      (fun z => ⟨Φ ⟨z, fun _ => ⟨1, one_pos⟩⟩, by simp⟩)
      ((continuous_fst.comp hpair.continuous).comp Φ.symm.continuous)

end Teichmuller.FiniteAreaSanity

end
