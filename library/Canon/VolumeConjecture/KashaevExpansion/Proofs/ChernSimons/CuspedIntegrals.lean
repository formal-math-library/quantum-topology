/-
Integrals of densities over singular simplices of hyperbolic space read in coordinates.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Covariance

/-!
# Integrals of densities over simplices

A density `f` against `dx dy dt` is integrated over a simplex `τ` in the coordinates `(x, y, t)` by
pulling it back to the coordinates of the standard tetrahedron.  A simplex of the space completed
at ideal points is read by coordinates that are zero at these points; only its points in
hyperbolic space matter when it is smooth off its vertices.

## Main definitions

* `VolumeConjecture.Expansion.simplexIntegral f τ`: the integral of a density over a simplex.
* `VolumeConjecture.Expansion.completedCoords`: coordinates on a completed space.
* `VolumeConjecture.Expansion.IsSmoothOffVertices`: smoothness off the vertices.
-/

noncomputable section

open MeasureTheory Manifold
open scoped ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- A map of the standard tetrahedron in the coordinates `(t₁, t₂, t₃)` of the tetrahedron,
with the value at the first vertex outside. -/
def simplexCoords (τ : stdSimplex ℝ (Fin 4) → ℂ × ℝ) (x : Fin 3 → ℝ) : ℂ × ℝ :=
  open Classical in
  if h : x ∈ affineSimplex 3 then τ (affineSimplex.toStdSimplex ⟨x, h⟩)
  else τ (stdSimplex.vertex 0)

/-- The pull back of a density by a map into the coordinates `(x, y, t)`. -/
def simplexPullback (f : ℂ × ℝ → ℂ) (c : (Fin 3 → ℝ) → ℂ × ℝ) (x : Fin 3 → ℝ) : ℂ :=
  (coordinateBasis.det fun j => fderivWithin ℝ c (affineSimplex 3) x (Pi.single j (1 : ℝ))) •
    f (c x)

/-- The integral of a density over a simplex read in the coordinates `(x, y, t)`. -/
def simplexIntegral (f : ℂ × ℝ → ℂ) (τ : stdSimplex ℝ (Fin 4) → ℂ × ℝ) : ℂ :=
  ∫ x in affineSimplex 3, simplexPullback f (simplexCoords τ) x

/-- The coordinates of hyperbolic space with a set of ideal points added, zero at these. -/
def completedCoords {P : Type*} (y : UpperHalfSpace ⊕ P) : ℂ × ℝ :=
  Sum.elim coords (fun _ => 0) y

/-- A simplex read in coordinates is smooth off its vertices: a smooth map of an open set
containing the points with two nonzero weights restricts to it there. -/
def IsSmoothOffVertices (τ : stdSimplex ℝ (Fin 4) → ℂ × ℝ) : Prop :=
  ∃ (U : Set (Fin 4 → ℝ)) (c : (Fin 4 → ℝ) → ℂ × ℝ), IsOpen U ∧ ContDiffOn ℝ ∞ c U ∧
    ∀ x : stdSimplex ℝ (Fin 4), (∃ a b, a ≠ b ∧ x a ≠ 0 ∧ x b ≠ 0) → x.1 ∈ U ∧ τ x = c x.1

end VolumeConjecture.Expansion

end
