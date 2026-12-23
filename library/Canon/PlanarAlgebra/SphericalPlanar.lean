import Canon.PlanarAlgebra.Basic

/-!
# Spherical planar algebras

A spherical planar algebra is a planar algebra whose partition function is an invariant of
networks on the sphere.
-/

universe u v w

namespace PlanarAlgebraB.Presentation

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- A spherical planar algebra: a planar algebra whose partition function is an invariant of
networks on the sphere, that is, has the same value at any two labelled networks that a smooth
isotopy of the sphere carries onto each other
(`PlanarAlgebraB.Presentation.isSphericalPlanar_iff_isotopy_invariant`).  The general planar
algebra with presenting map `Φ` is a planar algebra (`IsPlanar`) if the closed networks with
unshaded outer region and the tangles on one straight string span one-dimensional spaces, and the
two closed loops are non-zero.  Its partition function is such an invariant if it does not change
when the outermost string passes through the point at infinity (`IsSpherical`).
See more: jones-planar-algebras-i p.24 -/
def IsSphericalPlanar (Φ : Presentation K L P incl) : Prop :=
  Φ.IsPlanar ∧ Φ.IsSpherical

end PlanarAlgebraB.Presentation
