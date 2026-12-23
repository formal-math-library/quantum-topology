import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Param
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# The sites of sphere handles

A split graph in space has a site for the handle of a grading sphere when the graph crosses a disc
of the level, in a box, along straight lines over the places of the points of the sphere, with
their colours, directions and framings, and the class is that of the surface outside the disc and
that of the sphere inside it.

## Main definitions

* `Canon.SphereHandle.slotSet`: where the lines cross the level.
* `Canon.SphereHandle.IsHandleSite`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.SphereHandle

open DecoratedSurface (gradingSlots gradingCoordinate gradingSphere)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- The places in the plane of the points of the grading sphere of degree `k`. -/
def slotSet (k : ℤ) : Set E2 :=
  range fun i : Fin (gradingSlots k).length ↦ gradingCoordinate ((gradingSlots k).get i)

/-- A graph in space, a class on its complement in the sphere, a function with a parametrised
regular level, and a box in which the graph consists of lines through a disc of the level, fit for
adding the handle of the grading sphere of degree `k`. -/
structure IsHandleSite (S : DecoratedSurface r) (k : ℤ) (G : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥G.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (f : SphereThree → ℝ) (e : S.surface.carrier → SphereThree) (Φ : E3 → E3)
    (d : E2 → S.surface.carrier) : Prop where
  isLocalDiffeomorph_box : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ
  injective_box : Function.Injective Φ
  contMDiff_fun : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  differential_ne_zero : ∀ q, f q = 0 → differential (𝓡 3) 𝓘(ℝ, ℝ) f q ≠ 0
  sign_box : ∀ y, SignType.sign (f (toSphereThree (Φ y))) = SignType.sign (y 0)
  isPreconnected_neg : IsPreconnected {q | f q < 0}
  contMDiff_param : ContMDiff (𝓡 2) (𝓡 3) ∞ e
  injective_param : Function.Injective e
  injective_differential : ∀ y, Function.Injective (differential (𝓡 2) (𝓡 3) e y)
  range_param : range e = f ⁻¹' {0}
  outward : ∀ y, IsOutward S.surface.orientation (ManifoldOrientation.sphere 3) f e y
  isLocalDiffeomorph_disc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d
  injective_disc : Function.Injective d
  oriented_disc : IsOrientationPreserving (standardOrientation 2) S.surface.orientation d
  param_disc : ∀ x, e (d x) = toSphereThree (Φ (slice x))
  disc_notMem_points : ∀ x, d x ∉ S.points
  disc_notMem_basePoint : ∀ x, d x ∉ range S.basePoint
  box_mem_iff : ∀ y, Φ y ∈ G.1.image ↔
    (!₂[y 1, y 2] : E2) ∈ slotSet k
  image_inter : G.inSphere.image ∩ f ⁻¹' {0} =
    e '' S.points ∪ (toSphereThree ∘ Φ ∘ slice) '' slotSet k
  coupon_ne_zero : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, f (G.inSphere.coupon c q) ≠ 0
  crossing : ∀ i s, ∀ t ∈ G.inSphere.domain s, G.inSphere.curve s t = e (S.point i).proj →
    G.inSphere.strandColour s = S.colour i ∧
      0 < (if S.sign i then (-1 : ℝ) else 1) *
        differential (𝓡 3) 𝓘(ℝ, ℝ) f (e (S.point i).proj) (G.inSphere.velocity s t) ∧
      ∃ a : ℝ, 0 < a ∧ ((G.inSphere.band s t).2 : E3) =
        a • differential (𝓡 2) (𝓡 3) e (S.point i).proj
          ((if S.sign i then (1 : ℝ) else -1) • (S.point i).2)
  crossing_slot : ∀ (i : Fin (gradingSlots k).length) (s : G.inSphere.Strand),
    ∀ t ∈ G.inSphere.domain s,
    G.inSphere.curve s t =
      toSphereThree (Φ (slice (gradingCoordinate ((gradingSlots k).get i)))) →
    G.inSphere.strandColour s = (gradingSphere r k).colour i ∧
      0 < (if (gradingSphere r k).sign i then (-1 : ℝ) else 1) *
        differential (𝓡 3) 𝓘(ℝ, ℝ) f (G.inSphere.curve s t) (G.inSphere.velocity s t) ∧
      ∃ a : ℝ, 0 < a ∧ ((G.inSphere.band s t).2 : E3) =
        a • differential (𝓡 3) (𝓡 3) (toSphereThree ∘ Φ)
          (slice (gradingCoordinate ((gradingSlots k).get i)))
          (slice ((if (gradingSphere r k).sign i then (1 : ℝ) else -1) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  isCompatible : (G.sphereTriple θ).IsCompatible
  omega_outer : ∀ (j : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, ↥G.inSphere.imageᶜ))
    (j' : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, S.Punctured)),
    (∀ y, (j y : SphereThree) = e y) → (∀ y, (j' y : S.surface.carrier) = y) →
    ∀ z, θ (singularHomologyMap 1 j z) =
      RelativeCohomologyOne.toHomologyHom S.omega (singularHomologyMap 1 j' z)
  omega_inner : ∀ (j : C(↥(ball (0 : E2) 1 \ slotSet k), ↥G.inSphere.imageᶜ))
    (j' : C(↥(ball (0 : E2) 1 \ slotSet k), (gradingSphere r k).Punctured)),
    (∀ x, (j x : SphereThree) = toSphereThree (Φ (slice x))) →
    (∀ x, ((j' x).1 : UnitSphere 2) = SpherePlane.point x) →
    ∀ z, θ (singularHomologyMap 1 j z) =
      RelativeCohomologyOne.toHomologyHom (gradingSphere r k).omega (singularHomologyMap 1 j' z)

end Canon.SphereHandle

end
