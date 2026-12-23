import Canon.Other.Proofs.Manifold.Triangulation
import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Canon.Other.Proofs.Manifold.PL.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Piecewise-linear homeomorphisms of oriented singular 3-manifolds

Piecewise-linear homeomorphisms between the geometric realisations of finite complexes and the
condition that one between oriented singular 3-manifolds preserves orientation.
-/

open Set

namespace Canon

universe u u'

variable {V : Type u} {W : Type u'} [Fintype V] [Fintype W]

/-- A piecewise-linear homeomorphism between the geometric realisations of two finite simplicial
complexes: mutually inverse piecewise-linear maps.


-/
structure PLHomeomorph (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) where
  /-- The map. -/
  toFun : (V → ℝ) → W → ℝ
  /-- The inverse map. -/
  invFun : (W → ℝ) → V → ℝ
  /-- The map sends the first realisation into the second. -/
  mapsTo : MapsTo toFun (geometricRealization K) (geometricRealization L)
  /-- The inverse sends the second realisation into the first. -/
  mapsTo_inv : MapsTo invFun (geometricRealization L) (geometricRealization K)
  /-- The inverse undoes the map. -/
  leftInvOn : LeftInvOn invFun toFun (geometricRealization K)
  /-- The map undoes the inverse. -/
  rightInvOn : RightInvOn invFun toFun (geometricRealization L)
  /-- The map is piecewise linear. -/
  isPiecewiseAffineOn : IsPiecewiseAffineOn toFun (geometricRealization K)
  /-- The inverse is piecewise linear. -/
  isPiecewiseAffineOn_inv : IsPiecewiseAffineOn invFun (geometricRealization L)

variable [DecidableEq V] [DecidableEq W]

/-- The barycentric coordinates, in the increasing order of the vertices of a tetrahedron, of four
points. Its determinant is positive exactly when the points are a positively oriented frame of
the ordered tetrahedron. -/
def barycentricMatrix {K : OrderedSimplicialComplex V} (t : K.Simplex 3)
    (p : Fin 4 → V → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => p i (t j)

/-- A piecewise-linear homeomorphism of oriented singular 3-manifolds preserves orientation if,
wherever it is affine from part of one tetrahedron into another, it carries the orientation given
by the sign of the first to that given by the sign of the second.



-/
def PLHomeomorph.IsOrientationPreserving {M : OrientedSingularManifold V}
    {N : OrientedSingularManifold W}
    (h : PLHomeomorph M.toAbstractSimplicialComplex N.toAbstractSimplicialComplex) : Prop :=
  ∀ (t : M.Simplex 3) (t' : N.Simplex 3) (p : Fin 4 → V → ℝ),
    (∀ i, p i ∈ closedSimplex t.vertices) →
    (∀ w ∈ stdSimplex ℝ (Fin 4), h.toFun (∑ i, w i • p i) = ∑ i, w i • h.toFun (p i)) →
    (∀ i, h.toFun (p i) ∈ closedSimplex t'.vertices) →
    0 ≤ ((M.sign t : ℤ) : ℝ) * (barycentricMatrix t p).det *
      (((N.sign t' : ℤ) : ℝ) * (barycentricMatrix t' fun i => h.toFun (p i)).det)

end Canon
