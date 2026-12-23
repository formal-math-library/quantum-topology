import Canon.Other.Proofs.Lemmas.Skein.Height.Change
import Canon.Other.Proofs.Lemmas.Skein.PlanarTrivialCircle
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# The class of a knot over a circle of a plane chart

A knot in a thickened surface that lies over the unit circle of an embedded oriented plane is, up
to a power of `-A³`, the scalar `-(A² + A⁻²)`, at whatever heights it runs.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein.PlanarCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- A knot whose projection is the image of the unit circle under an orientation preserving
embedding of the plane is, up to framing, `-(A² + A⁻²)` times the empty link. -/
theorem mk_isFramingMultiple_of_circle (hE : finrank ℝ E = 2)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.numComponents = 1)
    {f : ℝ × ℝ → F} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving planeOrientation o f)
    (hcurve : ∀ i t, (L.curve i t).1 = f (circleCurve t)) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A L)
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra o R A)) := by
  let φ := SkeinAlgebra.inducedMap R A hf hinj ho
  have h1 : φ (SkeinAlgebra.mk planeOrientation R A (circleKnot half)) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1 := by
    rw [show SkeinAlgebra.mk planeOrientation R A (circleKnot half) =
        -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra planeOrientation R A) from
      mk_circleKnot R A, map_smul, map_one]
  rw [← h1, SkeinAlgebra.inducedMap_mk]
  set K := (circleKnot half).map (contMDiff_thicken hf) (hinj.prodMap injective_id)
    (isOrientationPreserving_thicken hf ho).injective_mfderiv
  have hK : ∀ j t, (K.curve j t).1 = f (circleCurve t) := fun _ t => congrArg f rfl
  refine mk_isFramingMultiple_of_heightChange hE (finCongr (m := K.numComponents) (by rw [hL]; rfl))
    (fun i t => (hK _ t).trans (hcurve i t).symm) (fun i t => .inl ?_) fun i j t u h hlt => ?_
  · rw [show (fun u => (L.curve i u).1) = f ∘ circleCurve from funext (hcurve i)]
    have hd := (hasDerivAt_circleCurve t).hasFDerivAt.hasMFDerivAt
    show mfderiv 𝓘(ℝ) I (f ∘ circleCurve) t (1 : ℝ) ≠ _
    rw [mfderiv_comp t (hf.mdifferentiableAt (by simp)) hd.mdifferentiableAt]
    intro h0
    have h0' : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) circleCurve t (1 : ℝ) = 0 :=
      ho.injective_mfderiv _ (h0.trans (map_zero _).symm)
    rw [hd.mfderiv] at h0'
    replace h0' : (1 : ℝ) • ((-Real.sin (2 * Real.pi * t) * (2 * Real.pi),
        Real.cos (2 * Real.pi * t) * (2 * Real.pi)) : ℝ × ℝ) = 0 := h0'
    simp [Prod.ext_iff, Real.pi_ne_zero] at h0'
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp [h0'] at this
  · rw [hcurve, hcurve] at h
    have := Fin.subsingleton_iff_le_one.2 hL.le
    obtain rfl : i = j := Subsingleton.elim _ _
    obtain ⟨-, k, rfl⟩ := (circleKnot half).isFramedLinkBand.injective (0 : Fin 1) (0 : Fin 1) t u
      (Prod.ext (hinj h) rfl)
    refine absurd hlt ?_
    rw [show L.curve i (t + k) = L.curve i t by
      simpa using ((FramedLink.periodic_curve L i).int_mul k t)]
    exact lt_irrefl _

end Canon.Skein.PlanarCircle

end
