import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory Limits

namespace RT.Witnesses.AlgebraicGeometry.Group.Torsor.Connection

open _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `ℚ[x₀, x₁]` by total degree. -/
abbrev p1Grading : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

/-- The projective line `ℙ¹_ℚ = Proj ℚ[x₀, x₁]`. -/
noncomputable abbrev projectiveLine : Scheme.{0} := Proj p1Grading

/-- The structure morphism `ℙ¹_ℚ ⟶ Spec ℚ[x₀, x₁]₀`, the `q` of the first target
`Pic.Degree projectiveLineToBase`. -/
noncomputable def projectiveLineToBase :
    projectiveLine ⟶ Spec (CommRingCat.of (p1Grading 0)) :=
  Proj.toSpecZero p1Grading

end RT.Witnesses.AlgebraicGeometry.Group.Torsor.Connection
