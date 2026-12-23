import Canon.TangleGeneral.Assembly.Proofs.StepBandCaps
import Canon.TangleGeneral.Assembly.Proofs.StepPoleSphere

/-!
# Values of universal caps of a step at a pole

At a point of the band over a parameter whose slice is the labelled sphere, theories on the sphere
give the configurations, and the value of those whose boundary has a universal cap is a weak
equivalence once these are the theories on the lower half.

## Main results

* `TangleGeneral.isWeakEquivalence_capPairs_fibreValue`: **values at a pole.**
-/

open CategoryTheory Simplicial Opposite Limits
open CartesianMonoidalCategory (snd)
open MonoidalCategory
open HigherBord HigherCat HigherTangle
open TangleGeneral.Slices (labelPlane SlicedLabel)
open TangleGeneral.Glued
open TangleGeneral.Descent (Planes singularSpace pointVertex)
open TangleGeneral.Values (shapeMap basedPlane capClasses)
open CobordismLow.Local (cornerBoundary_le capPairs)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral

variable {c m d : ℕ} {T : SSet.{0}} {B₀ : Type} [TopologicalSpace B₀]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop B₀)
  (π : C(B₀ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Planes 0 (c + 1) (m + 1)))
  (b : C(B₀ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, SlicedLabel 0 (c + 1) (m + 1)))
  (hb : ∀ z, labelPlane 0 (c + 1) (m + 1) (b z) = π z)
  {C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))} (x : C.Obj)
  {M : SSet.{0}} {Lab Disc Band : M.Subcomplex} (hBL : Band ≤ Lab) (hBD : Band ≤ Disc)
  (proj : (Disc : SSet.{0}) ⟶ T)
  (labelRead : (Lab : SSet.{0}) ⟶ singularSpace (SlicedLabel 0 (c + 1) (m + 1)))
  (θ : singularSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ⊗ T ≅ (Band : SSet.{0}))
  (hθ : θ.hom ≫ SSet.Subcomplex.homOfLE hBD ≫ proj = snd _ T)
  (hread : SSet.Subcomplex.homOfLE hBL ≫ labelRead =
    θ.inv ≫ bandSimplices (q ≫ extSing.toSing B₀) b)
  (s₀ : (Band : SSet.{0}) _⦋0⦌)
  (w : C(PUnit, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
  (hw : (TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex = (θ.inv.app _ s₀).1)
  (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ Values.RadiusSphere (m + 1))
  (hφ : ∀ y, Values.spherePlane c (m + 1) (φ y) =
    extSlicePlanes q π ((SSet.Subcomplex.homOfLE hBD ≫ proj).app _ s₀) y)
  (hpole : φ (w PUnit.unit) ∈ Values.offPole (m + 1) (Values.southPole (m + 1)))

include hw hpole in
/-- **At a pole the values of boundaries with universal caps are a weak equivalence**, as these
boundaries are the theories on the lower half. -/
theorem isWeakEquivalence_capPairs_fibreValue (hQ : Values.SphereCaps c m)
    (hC : IsTangleTarget (c + 1) (N := c + 1 + (m + 1 + 1)) C)
    (hY : Values.IsPlane (basedPlane (c + 1 + m) (Canon.InjectiveReplacement.obj C)
      (imageObj (Canon.InjectiveReplacement.unit C) x))) :
    Canon.IsWeakEquivalence ((capPairs
      (Values.sphereBoundary c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x))
      (mapSpace.precomp (shapeMap cornerBoundary_le) _) (capClasses hY)).ι ≫
        pullback.fst _ _ ≫ sphereConfigurations q π _ φ hφ C x ≫
          fibreValue (timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread)
            (timedBandValues_snd q π b hb x hBL hBD proj labelRead θ hθ hread) s₀) :=
  isWeakEquivalence_capPairs_bandValue q π C x (labelPlane 0 (c + 1) (m + 1)) b hb θ.inv
    (sphereBand_proj θ hθ) hread s₀ w hw φ hφ hpole hQ hC.replacement hC.isNFoldSegal.1
    (fun e ↦ hC.kanComplex e.unop) hY _
    (bandFibre_fibreValue (timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread)
      (timedBandValues_snd q π b hb x hBL hBD proj labelRead θ hθ hread) s₀)

end TangleGeneral
