/-
Tests for the homomorphism of operator algebras given by filling punctures.
-/
import Canon.Published3.QuantumRep.FillOperator
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.Punctured.Fill

/-!
# Tests for `Published3.QuantumRep.fillOperator`

* A framed link of the punctured surface goes to the same framed link.
* On the once-punctured torus the curves keep their slopes, the loop round the puncture goes to the
  value of a trivial loop, and the homomorphism is onto.
-/

namespace Published3.QuantumRep

open _root_.QuantumRep Function
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The class of a framed link of the punctured surface goes to the class of the same framed link of
the whole surface. -/
theorem fillOperator_mk (o : Manifold.Orientation I S) (U : TopologicalSpace.Opens S) (A : ℂˣ)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (U × ℝ)) (L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (h : (L' : Set (S × ℝ)) = Prod.map Subtype.val id '' (L : Set (U × ℝ))) :
    fillOperator o U A (radicalQuotientMk (o.restrictOpens U) A
        (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens U)) ℂ A L)) =
      radicalQuotientMk o A (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L') :=
  congrArg (radicalQuotientMk o A) (Skein.SkeinModule.map_prodMap_id_mk_of_coe_eq
    contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves U) h)

/-- On the once-punctured torus the curve of slope `(p, q)` goes to the curve of slope `(p, q)`, and
the loop round the puncture goes to the value `-(A² + A⁻²)` of a trivial loop. -/
theorem fillOperator_puncturedTorus (A : ℂˣ) :
    (∀ u : ℤ × ℤ, IsCoprime u.1 u.2 →
      fillOperator Surface.torusOrientation Surface.puncturedTorus A
          (radicalQuotientMk _ A (Skein.Punctured.slopeClass _ ℂ A u)) =
        radicalQuotientMk _ A
          (Skein.curveClass Surface.torusOrientation ℂ A (Skein.torusCurve u.1 u.2))) ∧
      fillOperator Surface.torusOrientation Surface.puncturedTorus A
          (radicalQuotientMk _ A (Skein.Punctured.punctureClass _ ℂ A)) =
        -(((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) • 1) := by
  refine ⟨fun u hu => congrArg (radicalQuotientMk _ A)
      (Skein.Punctured.mapAlgHom_val_slopeClass _ ℂ A
        (Manifold.Orientation.restrictOpens_preserves _ _) hu),
    (congrArg (radicalQuotientMk _ A) (Skein.Punctured.mapAlgHom_val_punctureClass _ ℂ A
      (Manifold.Orientation.restrictOpens_preserves _ _))).trans ?_⟩
  rw [map_neg, map_smul, map_one]

/-- Filling the puncture of the once-punctured torus gives all operators of the torus. -/
theorem fillOperator_torus_surjective (A : ℂˣ) :
    Surjective (fillOperator Surface.torusOrientation Surface.puncturedTorus A) := by
  intro y
  obtain ⟨y, rfl⟩ := radicalQuotientMk_surjective _ A y
  obtain ⟨x, rfl⟩ := (Skein.Punctured.surjective_and_linearIndependent_of_map_slopeClass _ ℂ A
    (Skein.SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective
      (Manifold.Orientation.restrictOpens_preserves _ _)) (AddEquiv.refl _)
    fun u hu => Skein.Punctured.mapAlgHom_val_slopeClass _ ℂ A _ hu).1 y
  exact ⟨radicalQuotientMk _ A x, rfl⟩

end Published3.QuantumRep
