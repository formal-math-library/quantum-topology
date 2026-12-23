/-
The symmetric quantum torus acting on a skein module along a boundary torus.
-/
import Canon.Knot.Complement
import Canon.Knot.Framing
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar
import Canon.Manifold.Orientation.Sphere
import Canon.Skein.CollarAction
import Canon.Skein.Functoriality
import Canon.Skein.SolidTorus

/-!
# The action of the symmetric quantum torus at a boundary torus

The skein algebra of the torus acts on the skein module of a 3-manifold along a collar of a
boundary torus, and it is the symmetric part of the quantum torus by the isomorphism of Frohman
and Gelca. Together they make the skein module a module over that symmetric part.

## Main definitions

* `Skein.peripheralAction h R A`: the resulting homomorphism into the endomorphisms.
* `Skein.KnotSkeinModule K R A`: the skein module of the complement of a knot of the 3-sphere.
* `Skein.KnotSkeinModule.empty K R A`: the class of the empty link.
* `Skein.SphereSkeinModule R A`: the skein module of the 3-sphere, with `inclusionToSphere`.
* `Skein.IsKnotPeripheralAction K A ρ`: `ρ` is that homomorphism for the collar of a zero-framed
  tube of the knot.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {e : (Circle × Circle) × ℝ → M}

/-- The skein module of a 3-manifold with a boundary torus as a module over the symmetric part
of the quantum torus: `e (m, l) + e (-m, -l)` acts as the threaded curve `(m, l)_T` of the
boundary glued along the collar. For a knot complement with the collar of a zero-framed tube the
first coordinate counts meridians and the second one longitudes, so `X + X⁻¹` is the meridian
and `Y + Y⁻¹` the null-homologous longitude.

See more: berest-samuelson-double-affine-hecke p.15
Convention: the parameter of the quantum torus is the Kauffman variable A; the torus is read through the isomorphism (m, l)_T ↦ e (m, l) + e (-m, -l), heights increasing towards the boundary. -/
def peripheralAction (h : IsCollarOfEnd Surface.torusOrientation o e) (R : Type*) [CommRing R]
    (A : Rˣ) : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (SkeinModule o R A) :=
  (collarAction h R A).comp (torusIdentification R A).symm.toAlgHom

/-- The Kauffman bracket skein module of the complement of a knot `K` of the 3-sphere, the
complement being oriented as an open subset of the sphere.

See more: berest-samuelson-double-affine-hecke p.13
Convention: the open complement stands for the exterior, which has the same framed links; standard orientation of the 3-sphere; coefficients in any commutative ring with a unit A. -/
@[implicit_reducible]
def KnotSkeinModule (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A

/-- The additive group of the skein module of a knot complement. -/
instance (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (R : Type*)
    [CommRing R] (A : Rˣ) : AddCommGroup (KnotSkeinModule K R A) :=
  inferInstanceAs (AddCommGroup (SkeinModule _ R A))

/-- The scalars on the skein module of a knot complement. -/
instance (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (R : Type*)
    [CommRing R] (A : Rˣ) : Module R (KnotSkeinModule K R A) :=
  inferInstanceAs (Module R (SkeinModule _ R A))

/-- The class of the empty link in the skein module of a knot complement.

See more: berest-samuelson-double-affine-hecke p.13 -/
def KnotSkeinModule.empty (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (R : Type*) [CommRing R] (A : Rˣ) : KnotSkeinModule K R A :=
  SkeinModule.mk _ R A ∅

/-- The skein module of the 3-sphere with its standard orientation.

See more: berest-samuelson-double-affine-hecke p.13
Convention: coefficients in any commutative ring with a unit A. -/
@[implicit_reducible]
def SphereSkeinModule (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  SkeinModule (Manifold.sphereOrientation 3) R A

/-- The additive group of the skein module of the 3-sphere. -/
instance (R : Type*) [CommRing R] (A : Rˣ) : AddCommGroup (SphereSkeinModule R A) :=
  inferInstanceAs (AddCommGroup (SkeinModule _ R A))

/-- The scalars on the skein module of the 3-sphere. -/
instance (R : Type*) [CommRing R] (A : Rˣ) : Module R (SphereSkeinModule R A) :=
  inferInstanceAs (Module R (SkeinModule _ R A))

/-- The class of the empty link in the skein module of the 3-sphere; that module is free on it.

See more: berest-samuelson-double-affine-hecke p.13 -/
def SphereSkeinModule.empty (R : Type*) [CommRing R] (A : Rˣ) : SphereSkeinModule R A :=
  SkeinModule.mk _ R A ∅

/-- The map of skein modules induced by the inclusion of a knot complement in the 3-sphere.

See more: berest-samuelson-double-affine-hecke p.6
Convention: the map ε of the source before the skein module of the 3-sphere is identified with the coefficients by the empty link. -/
def inclusionToSphere (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (R : Type*) [CommRing R] (A : Rˣ) : KnotSkeinModule K R A →ₗ[R] SphereSkeinModule R A :=
  SkeinModule.map _ _ R A Subtype.val

/-- The homomorphism `ρ` is the action of the boundary torus on the skein module of the
complement of the knot `K`: it is `Skein.peripheralAction` for the collar of some zero-framed
tube of `K` that is compatible with the orientations, so that `X + X⁻¹` acts as the meridian and
`Y + Y⁻¹` as the null-homologous longitude.

See more: berest-samuelson-double-affine-hecke p.15
Convention: the collar has the meridian circle first and the longitude second, heights increasing towards the knot; compatibility with the orientation of the sphere fixes the sign of the curve (1, 1). -/
def IsKnotPeripheralAction (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {R : Type*} [CommRing R] (A : Rˣ)
    (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R]
      Module.End R (KnotSkeinModule K R A)) : Prop :=
  ∃ T : Knot.Tube K, T.IsZeroFramed ∧
    ∃ h : IsCollarOfEnd Surface.torusOrientation
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T),
      ρ = peripheralAction h R A

end Skein

end
