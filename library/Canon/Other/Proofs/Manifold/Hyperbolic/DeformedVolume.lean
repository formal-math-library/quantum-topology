import Canon.Other.Proofs.Knot.ExteriorMeridian
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation
import Mathlib.Data.Set.Card

/-!
# Volumes of deformed hyperbolic structures

The volume of a possibly incomplete structure, read from its developing map on a fundamental
domain, and the volume of the structure on a knot complement in which the meridian turns about a
geodesic by a given angle.
-/

noncomputable section

open MeasureTheory OnePoint
open scoped ENNReal unitInterval

namespace Canon

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The structure `D` has volume `v`: for a measurable set `s` that meets every orbit of `Γ` once,
`v` is the integral over hyperbolic space of the number of points of `s` that develop to each point.

-/
def HasDevelopedVolume (D : HyperbolicDevelopingPair Γ) (v : ℝ) : Prop :=
  0 ≤ v ∧ ∃ s : Set UpperHalfSpace3, MeasurableSet s ∧ (∀ p, ∃! γ : Γ, γ • p ∈ s) ∧
    ∫⁻ y, ((s ∩ D.developingMap ⁻¹' {y}).encard : ℝ≥0∞) ∂hyperbolicMeasure = ENNReal.ofReal v

/-- The surgery coefficient of a cone structure in which the meridian turns by `2 π a`. -/
def coneCoefficient (a : ℝ) : OnePoint (ℝ × ℝ) :=
  if a = 0 then ∞ else ((a⁻¹, 0) : ℝ × ℝ)

/-- The family `F` is a path from the complete structure `φ`, along which the complex lengths of
the meridian `m` and the longitude `l` of the torus `e ()` are continued from `0`, to a structure
in which the meridian turns about a geodesic by `2 π a`, or to a cusp if `a = 0`. -/
def IsConeDeformation {M : Type*} [TopologicalSpace M] {U : Set M} (e : Unit → Torus → M)
    (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (F : I → HyperbolicDevelopingPair Γ) (m l : Γ) (a : ℝ) : Prop :=
  IsDeformationOfComplete F ∧ IsPeripheralPair e φ () m l ∧ ∃ L : C(I, ℂ × ℂ), L 0 = 0 ∧
    (∀ t, HasComplexLengths ((F t).holonomy m) ((F t).holonomy l) (L t).1 (L t).2) ∧
    HasSurgeryCoefficient e φ (F 1) () m l (L 1).1 (L 1).2 (coneCoefficient a)

/-- `v` is the volume of a structure on the complement of the knot `K`, at the end of a
deformation of the complete one, in which the meridian turns about a geodesic by `2 π a`, or which
has a cusp if `a = 0`. -/
def IsVolumeOfDeformedStructure (K : Set SphereThree) (a v : ℝ) : Prop :=
  ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), tubeCore τ = K ∧
    IsCuspedHyperbolicManifold ↥(knotExterior τ) (fun _ : Unit => ⇑hτ.exteriorTorusMap) ∧
    ∃ Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
      IsUniformizingGroup Γ (manifoldInterior 3 ↥(knotExterior τ)) ∧
      ∃ (φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
        (F : I → HyperbolicDevelopingPair Γ) (m l : Γ),
        IsConeDeformation (fun _ : Unit => ⇑hτ.exteriorTorusMap) φ F m l a ∧
        HasDevelopedVolume (F 1) v

/-- `Vol_a K` is `v`: the volume of the structure on the complement of the knot `K`, deformed from
the complete one, in which the meridian turns about a geodesic by `2 π a`, its holonomy having the
eigenvalues `exp (± π i a)`; for `a = 0` that structure has a cusp. Such structures exist and all of
them have the volume `v`.

-/
def HasDeformedKnotVolume (K : Set SphereThree) (a v : ℝ) : Prop :=
  IsVolumeOfDeformedStructure K a v ∧ ∀ w, IsVolumeOfDeformedStructure K a w → w = v

end Canon

end
