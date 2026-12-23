import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.FlatConnection.RepresentationVariety

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K]

/-- The projective line `ℙ¹_K = Proj K[X₀, X₁]`, the first target curve `Σ`. -/
abbrev projectiveLine : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)

end QT.Witnesses.Geometry.Manifold.FlatConnection.RepresentationVariety
