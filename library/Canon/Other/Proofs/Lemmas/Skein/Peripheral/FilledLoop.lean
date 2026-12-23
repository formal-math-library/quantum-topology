import Canon.Other.Proofs.Lemmas.Skein.OpenSurfaceCurve
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.PunctureClass
import Canon.Other.Proofs.Lemmas.Skein.PlanarTrivialCircle

/-!
# Loops around a puncture in the filled surface

In the surface with the puncture filled in, a round loop of a puncture chart bounds the disc of
the chart, so it is a trivial circle.  The flat lift of any other loop around the puncture is a
trivial circle times a power of `-A³`, with the same power for `A⁻¹`; if the thickened surface
embeds in space, the bracket shows that the power is zero.

## Main results

* `Canon.Skein.IsPunctureChart.map_val_loop`: the round loop is `-(A² + A⁻²)`;
* `Canon.Skein.map_val_flatLift_of_isPeripheralAt`: so is the flat lift of every loop around the
  puncture, when the thickening of the surface embeds in space.
-/

noncomputable section

open Module Real
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein

open PlanarCircle (circleCurve circleKnot circleBand half planeModel)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : ManifoldOrientation I S} {U : TopologicalSpace.Opens S} {v : S}

/-- The coordinates of the plane of complex numbers. -/
def complexCoords : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

/-- The reflection of the plane in its first axis. -/
def axisReflection : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma preservesOrientationAt_axisReflection (p : ℝ × ℝ) :
    PreservesOrientationAt PlanarCircle.planeOrientation
      (-PlanarCircle.planeOrientation) axisReflection p := by
  have hd : differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) axisReflection p = axisReflection :=
    (mfderiv_eq_fderiv (𝕜 := ℝ)).trans axisReflection.fderiv
  have hdet : LinearMap.det axisReflection.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [axisReflection, LinearMap.toMatrix_apply]
  refine (preservesOrientationAt_or_neg (o' := PlanarCircle.planeOrientation) ?_).resolve_left
    fun h => ?_
  · rw [hd]
    exact Function.Involutive.bijective fun a => by simp [axisReflection]
  · unfold PreservesOrientationAt at h
    rw [hd] at h
    have := (preservesOrientation_self_iff_det_pos _ _).1 h
    rw [hdet] at this
    norm_num at this

/-- In one of the two coordinate systems an injective immersion of the plane preserves
orientation. -/
lemma exists_orientedCoords {e : ℂ → S} (hE : finrank ℝ E = 2) (he : ContMDiff 𝓘(ℝ, ℂ) I ∞ e)
    (hi : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I e z)) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ, (L = complexCoords ∨ L = complexCoords.comp axisReflection) ∧
      IsOrientationPreserving PlanarCircle.planeOrientation o (e ∘ L) := by
  have hc : ∀ p, Function.Bijective (differential 𝓘(ℝ, ℝ × ℝ) I (e ∘ complexCoords) p) :=
      fun p => by
    have h : Function.Injective (differential 𝓘(ℝ, ℝ × ℝ) I (e ∘ complexCoords) p) := by
      unfold differential
      rw [mfderiv_comp p (he.mdifferentiableAt (by simp))
          complexCoords.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, complexCoords.fderiv]
      exact (hi _).comp Complex.equivRealProdCLM.symm.injective
    exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hE])).1
      (h : Function.Injective (differential 𝓘(ℝ, ℝ × ℝ) I (e ∘ complexCoords) p).toLinearMap)⟩
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (e ∘ complexCoords) :=
    he.comp complexCoords.contDiff.contMDiff
  have key : ∀ o' : ManifoldOrientation I S,
      PreservesOrientationAt PlanarCircle.planeOrientation o' (e ∘ complexCoords) 0 →
        IsOrientationPreserving PlanarCircle.planeOrientation o' (e ∘ complexCoords) :=
    fun o' h p => h.of_isPreconnected isPreconnected_univ (fun y _ => (hs.of_le (by simp)) y)
      (fun y _ => hc y) (Set.mem_univ _) (Set.mem_univ p)
  rcases preservesOrientationAt_or_neg (o := PlanarCircle.planeOrientation) (o' := o) (hc 0)
    with h | h
  · exact ⟨_, Or.inl rfl, key o h⟩
  · refine ⟨_, Or.inr rfl, fun p => PreservesOrientationAt.comp (g := e ∘ complexCoords) ?_
      (preservesOrientationAt_axisReflection p) (hs.mdifferentiableAt (by simp))
      axisReflection.differentiableAt.mdifferentiableAt⟩
    exact preservesOrientationAt_neg_left_iff.2 (key (-o) h (axisReflection p))

/-- In the filled surface a round loop of a puncture chart is a trivial circle. -/
theorem IsPunctureChart.map_val_loop {e : ℂ → S} (h : IsPunctureChart I U e v)
    (hE : finrank ℝ E = 2) (o : ManifoldOrientation I S) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra.inducedMap R A (o := o.restrict U) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U)
        (SkeinAlgebra.mk (o.restrict U) R A (h.loop one_pos).flatLift) =
      algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
  obtain ⟨L, hL, ho⟩ := exists_orientedCoords hE h.contMDiff h.injective_mfderiv (o := o)
  have hLs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (e ∘ L) := h.contMDiff.comp L.contDiff.contMDiff
  have hLi : Function.Injective (e ∘ L) := h.isOpenEmbedding.injective.comp (by
    rcases hL with rfl | rfl
    · exact Complex.equivRealProdCLM.symm.injective
    · exact Complex.equivRealProdCLM.symm.injective.comp
        (Function.Involutive.bijective fun a => by simp [axisReflection]).1)
  have hc : SkeinAlgebra.mk PlanarCircle.planeOrientation R A (circleKnot half) =
      algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact PlanarCircle.mk_circleKnot R A
  have hmap := congrArg (SkeinAlgebra.inducedMap R A hLs hLi ho) hc
  rw [SkeinAlgebra.inducedMap_mk, AlgHom.commutes] at hmap
  obtain ⟨γ', hγ'⟩ := SimpleClosedCurve.exists_curve_val (o := o) U (h.loop one_pos)
  rw [SimpleClosedCurve.map_val_flatLift U _ γ' hγ']
  refine Eq.trans ?_ hmap
  obtain ⟨r, hr⟩ : ∃ r : Bool, ∀ t, γ' (if r then -t else t) = e (L (circleCurve t)) := by
    have key : ∀ t, γ' t = e (complexCoords (circleCurve t)) := fun t => by
      rw [hγ', IsPunctureChart.loop_apply, one_smul]
      refine congrArg e ?_
      simp only [complexCoords, circleCurve, SimpleClosedCurve.unitCircle,
        ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply]
      rw [show (2 * (π : ℂ) * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_ofReal_mul_I]
    rcases hL with rfl | rfl
    · exact ⟨false, fun t => key t⟩
    · refine ⟨true, fun t => (key (-t)).trans (congrArg (e ∘ complexCoords) ?_)⟩
      simp [circleCurve, axisReflection]
  refine (SkeinAlgebra.mk_eq_of_isIsotopic o R A (.rel _ _
    (.of_band_eq (Equiv.refl (Fin 1)) (fun _ => r) fun i t => ?_))).symm
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (e ∘ L) (circleCurve t) :=
    hLs.mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval) half :=
    mdifferentiableAt_id
  show γ'.flatBand (if r then -t else t) = tangentMap planeModel (I.prod 𝓘(ℝ))
      (Prod.map (e ∘ L) id : _ × openUnitInterval → _ × openUnitInterval) (circleBand half t)
  simp only [tangentMap, SimpleClosedCurve.flatBand, circleBand, equivTangentBundleProd]
  refine Bundle.TotalSpace.ext (Prod.ext (hr t) rfl) (heq_of_eq ?_)
  rw [mfderiv_prodMap h₁ h₂, mfderiv_id]
  show ((0 : E), (1 : ℝ)) = (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e ∘ L) (circleCurve t) 0, (1 : ℝ))
  exact Prod.ext (map_zero _).symm rfl

/-- A loop whose flat lift is over `ℤ[T, T⁻¹]` the power `k` of `-T³` times that of a round loop is
in the filled surface that power of `-A³`, and that of `-A⁻³`, times a trivial circle. -/
lemma IsPunctureChart.map_val_flatLift [T2Space S] {e : ℂ → S} (he : IsPunctureChart I U e v)
    (hE : finrank ℝ E = 2) (o : ManifoldOrientation I S) (γ : SimpleClosedCurve I U) {k : ℤ}
    (hk : SkeinModule.mk (thickeningOrientation (o.restrict U)) ℤ[T;T⁻¹]
        (LaurentPolynomial.isUnit_T 1).unit γ.flatLift =
      (↑((-((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k) : ℤ[T;T⁻¹]) •
        SkeinModule.mk _ _ _ (he.loop one_pos).flatLift)
    (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra.inducedMap R A (o := o.restrict U) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U)
        (SkeinAlgebra.mk (o.restrict U) R A γ.flatLift) =
      (↑((-(A ^ 3)) ^ k) : R) • algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ∧
    SkeinAlgebra.inducedMap R A (o := o.restrict U) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U)
        (SkeinAlgebra.mk (o.restrict U) R A γ.flatLift) =
      (↑((-(A⁻¹ ^ 3)) ^ k) : R) • algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
  obtain ⟨h₁, h₂⟩ := mk_flatLift_eq_zpow_smul hE (o.restrict U) γ (he.loop one_pos) hk R A
  have hl := he.map_val_loop hE o R A
  exact ⟨(congrArg _ h₁).trans ((map_smul _ _ _).trans (congrArg _ hl)),
    (congrArg _ h₂).trans ((map_smul _ _ _).trans (congrArg _ hl))⟩

/-- In the filled surface every loop around the puncture is a trivial circle, if the thickened
surface embeds in space. -/
theorem map_val_flatLift_of_isPeripheralAt [T2Space S] [BoundarylessManifold I S]
    (hE : finrank ℝ E = 2) (o : ManifoldOrientation I S)
    {f : S × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hfo : IsOrientationPreserving (thickeningOrientation o) (standardOrientation 3) f)
    {B : ℂˣ} (hB : (B : ℂ) = 2)
    (ε : SkeinModule (standardOrientation 3) ℂ B →ₗ[ℂ] ℂ)
    (hε : ε (SkeinModule.map ℂ _ hf hinj hfo
      (1 : SkeinAlgebra o ℂ B)) ≠ 0)
    {γ : SimpleClosedCurve I U} (hγ : γ.IsPeripheralAt v) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra.inducedMap R A (o := o.restrict U) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U)
        (SkeinAlgebra.mk (o.restrict U) R A γ.flatLift) =
      algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
  obtain ⟨e, he, k, hk⟩ := exists_loop_isFramingMultiple hE (o.restrict U) ℤ[T;T⁻¹]
    (LaurentPolynomial.isUnit_T 1).unit hγ
  suffices hk0 : k = 0 by simpa [hk0] using (he.map_val_flatLift hE o γ hk R A).1
  have h := (he.map_val_flatLift hE o γ hk ℂ B).1.symm.trans
    (he.map_val_flatLift hE o γ hk ℂ B).2
  rw [Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul] at h
  have hlin : ∀ (a : ℂ) (x : SkeinAlgebra o ℂ B),
      ε (SkeinModule.map ℂ B hf hinj hfo (a • x : SkeinAlgebra o ℂ B)) =
        a * ε (SkeinModule.map ℂ B hf hinj hfo x) := fun a x =>
    (congrArg ε ((SkeinModule.map ℂ B hf hinj hfo).map_smul a x)).trans (ε.map_smul a _)
  have h' := (hlin _ _).symm.trans
    ((congrArg (fun x : SkeinAlgebra o ℂ B => ε (SkeinModule.map ℂ B hf hinj hfo x)) h).trans
      (hlin _ _))
  have h8 : ((-8 : ℂ) ^ k) = (-8 : ℂ) ^ (-k) := by
    have hδ : -((B : ℂ) ^ 2 + ((B⁻¹ : ℂˣ) : ℂ) ^ 2) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val, hB]; norm_num
    have h'' := mul_right_cancel₀ hδ (mul_right_cancel₀ hε h')
    simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, hB] at h''
    norm_num at h''
    rw [zpow_neg, ← inv_zpow]
    convert h'' using 2
    norm_num
  have h8' : (8 : ℝ) ^ k = (8 : ℝ) ^ (-k) := by simpa using congrArg (‖·‖) h8
  have := zpow_right_injective₀ (by norm_num) (by norm_num) h8'
  omega

end Canon.Skein

end
