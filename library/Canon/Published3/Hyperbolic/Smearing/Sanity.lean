/-
Tests for smearing.
-/
import Canon.Lemmas.Topology.ProperlyDiscontinuous
import Canon.Published3.Hyperbolic.Smearing

/-!
# Tests for smearing

The isometries that take a point to a region have the volume of the region as their measure.  The
smeared chain of a simplex has the volume of the manifold as its total mass, and each point of the
simplex is spread uniformly over the manifold.  It depends neither on the fundamental domain nor on
the place of the simplex in hyperbolic space, and it commutes with the passage to faces.
-/

namespace Published3.SmearingSanity

open Published3.Hyperbolic MeasureTheory Metric _root_.Hyperbolic
open _root_.Hyperbolic.UpperHalfSpace (basePoint)
open scoped MatrixGroups

variable {X : Type} [TopologicalSpace X] {k m : ℕ}

/-- The isometric copy `p ∘ g ∘ σ` of a simplex depends continuously on the isometry `g`. -/
theorem continuous_isometricCopy (S : CompleteStructure X)
    (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace)) : Continuous (isometricCopy S σ) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun x : SL(2, ℂ) × stdSimplex ℝ (Fin (k + 1)) => (x.1, σ x.2) := by fun_prop
  have h2 := @Continuous.comp _ _ _ _ _ _ _ _ UpperHalfSpace.continuous_sl_smul h1
  simp only [Function.comp_def] at h2
  exact S.homeomorph.symm.continuous.comp (continuous_quotient_mk'.comp h2)

/-- The isometries of the group of the manifold do not change the isometric copies. -/
theorem isometricCopy_mul (S : CompleteStructure X)
    (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace)) {a : SL(2, ℂ)} (ha : moebius a ∈ S.Γ)
    (g : SL(2, ℂ)) : isometricCopy S σ (a * g) = isometricCopy S σ g :=
  ContinuousMap.ext fun t => congrArg S.homeomorph.symm
    (Quotient.sound ⟨⟨moebius a, ha⟩, (mul_smul a g (σ t)).symm⟩)

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)]

/-- The normalised measure is a Haar measure. -/
theorem isHaarMeasure_isometryMeasure : (isometryMeasure : Measure SL(2, ℂ)).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _
    (((isOpen_ball.measure_pos volume (nonempty_ball.2 one_pos)).trans_le
      (measure_mono ball_subset_closedBall)).ne') (isCompact_closedBall _ _).measure_lt_top.ne

/-- The isometries that take a point `p` to a region `R` have the measure `vol R`. -/
theorem isometryMeasure_setOf_smul_mem (p : UpperHalfSpace) {R : Set UpperHalfSpace}
    (hR : MeasurableSet R) : isometryMeasure {g | g • p ∈ R} = volume R := by
  have h1 : isometryMeasure {g | g • basePoint ∈ R} = volume R := by
    have h := UpperHalfSpace.haar_mul_volume (Measure.haarMeasure smallMotions) basePoint hR
      (measurableSet_closedBall (x := basePoint) (ε := 1))
    rw [show Measure.haarMeasure smallMotions {g | g • basePoint ∈ closedBall basePoint 1} = 1 from
      Measure.haarMeasure_self, one_mul, mul_comm] at h
    exact h
  have := isHaarMeasure_isometryMeasure
  have := FrameFlow.isMulRightInvariant_of_isHaarMeasure isometryMeasure
  obtain ⟨s, hs, -⟩ := UpperHalfSpace.exists_sl_swap basePoint p
  rw [← h1, ← measure_preimage_mul_right isometryMeasure s {g | g • basePoint ∈ R}]
  congr 1
  ext g
  simp [mul_smul, hs]

variable [MeasurableSpace C(stdSimplex ℝ (Fin (k + 1)), X)]
  [BorelSpace C(stdSimplex ℝ (Fin (k + 1)), X)]

/-- The smeared chain of a measurable set of simplices: the measure of the isometries that take the
base point to the fundamental domain and the simplex to the set. -/
theorem smear_apply {S : CompleteStructure X} (hS : S.IsOriented) {D : Set UpperHalfSpace}
    (hD : IsFundamentalDomain S.Γ D) (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace))
    {B : Set C(stdSimplex ℝ (Fin (k + 1)), X)} (hB : MeasurableSet B) :
    smear hS hD σ B = isometryMeasure ({g | g • basePoint ∈ D} ∩ isometricCopy S σ ⁻¹' B) := by
  have hc := (continuous_isometricCopy S σ).measurable
  rw [smear, Measure.map_apply hc hB, Measure.restrict_apply (hc hB), Set.inter_comm]

/-- The total mass of the smeared chain is the volume of the fundamental domain, that is, of the
manifold. -/
theorem smear_univ {S : CompleteStructure X} (hS : S.IsOriented) {D : Set UpperHalfSpace}
    (hD : IsFundamentalDomain S.Γ D) (hDm : MeasurableSet D)
    (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace)) : smear hS hD σ Set.univ = volume D := by
  rw [smear_apply hS hD σ MeasurableSet.univ, Set.preimage_univ, Set.inter_univ,
    isometryMeasure_setOf_smul_mem basePoint hDm]

/-- The smeared chain depends neither on the fundamental domain nor on the place of the simplex: the
image of the simplex under an orientation-preserving isometry has the same smeared chain. -/
theorem smear_comp_isometry {S : CompleteStructure X} (hS : S.IsOriented)
    {D D' : Set UpperHalfSpace} (hD : IsFundamentalDomain S.Γ D) (hD' : IsFundamentalDomain S.Γ D')
    (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace)) (a : SL(2, ℂ)) :
    smear hS hD' ((⟨(a • ·), continuous_const_smul a⟩ : C(UpperHalfSpace, UpperHalfSpace)).comp σ) =
      smear hS hD σ := by
  have : Nonempty UpperHalfSpace := ⟨basePoint⟩
  have : Countable S.Γ := countable_of_finite_closedBall fun c r =>
    ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩
  have := isHaarMeasure_isometryMeasure
  have := FrameFlow.isMulRightInvariant_of_isHaarMeasure isometryMeasure
  refine Measure.ext fun B hB => ?_
  rw [smear_apply hS hD' _ hB, smear_apply hS hD σ hB,
    UpperHalfSpace.haar_inter_fundamentalDomain isometryMeasure hS hD hD'
      ((continuous_isometricCopy S σ).measurable hB)
      (fun b hb g => by rw [Set.mem_preimage, isometricCopy_mul S σ hb, Set.mem_preimage])
      basePoint (a⁻¹ • basePoint)]
  refine Eq.trans ?_ (measure_preimage_mul_right isometryMeasure a _)
  congr 1
  ext g
  have h : isometricCopy S
      ((⟨(a • ·), continuous_const_smul a⟩ : C(UpperHalfSpace, UpperHalfSpace)).comp σ) g =
        isometricCopy S σ (g * a) :=
    ContinuousMap.ext fun t => congrArg S.proj (mul_smul g a (σ t)).symm
  simp [h, mul_smul]

/-- Each point of the simplex is spread uniformly: the smeared chain of the simplices that have this
point in an open subset of the manifold is the volume of the subset. -/
theorem smear_setOf_apply_mem {S : CompleteStructure X} (hS : S.IsOriented) {D : Set UpperHalfSpace}
    (hD : IsFundamentalDomain S.Γ D) (hDm : MeasurableSet D)
    (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace)) (t : stdSimplex ℝ (Fin (k + 1))) {U : Set X}
    (hU : IsOpen U) : smear hS hD σ {τ | τ t ∈ U} = volume (D ∩ S.proj ⁻¹' U) := by
  have : Nonempty UpperHalfSpace := ⟨basePoint⟩
  have : Countable S.Γ := countable_of_finite_closedBall fun c r =>
    ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩
  have := isHaarMeasure_isometryMeasure
  have hB : MeasurableSet {τ : C(stdSimplex ℝ (Fin (k + 1)), X) | τ t ∈ U} :=
    (hU.preimage (continuous_eval_const t)).measurableSet
  have hp : Continuous S.proj := S.homeomorph.symm.continuous.comp continuous_quotient_mk'
  rw [smear_apply hS hD σ hB,
    UpperHalfSpace.haar_inter_fundamentalDomain isometryMeasure hS hD hD
      ((continuous_isometricCopy S σ).measurable hB)
      (fun b hb g => by rw [Set.mem_preimage, isometricCopy_mul S σ hb, Set.mem_preimage])
      basePoint (σ t),
    ← isometryMeasure_setOf_smul_mem (σ t) (hDm.inter (hU.preimage hp).measurableSet)]
  rfl

/-- Smearing commutes with the passage to faces, and with every change of the parameters of the
simplex. -/
theorem map_comp_smear [MeasurableSpace C(stdSimplex ℝ (Fin (m + 1)), X)]
    [BorelSpace C(stdSimplex ℝ (Fin (m + 1)), X)] {S : CompleteStructure X} (hS : S.IsOriented)
    {D : Set UpperHalfSpace} (hD : IsFundamentalDomain S.Γ D)
    (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace))
    (f : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (k + 1)))) :
    (smear hS hD σ).map (fun τ => τ.comp f) = smear hS hD (σ.comp f) := by
  rw [smear, Measure.map_map (ContinuousMap.continuous_precomp f).measurable
    (continuous_isometricCopy S σ).measurable]
  rfl

end Published3.SmearingSanity
