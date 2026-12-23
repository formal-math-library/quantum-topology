/-
Gluings of ideal tetrahedra of hyperbolic 3-space.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Published2.IdealTetrahedron.DihedralAngle
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Gluings of ideal tetrahedra

Ideal tetrahedra of hyperbolic 3-space are glued along their faces by isometries. The combinatorics
of the gluing is a `TetrahedralGluing`.

## Main definitions

* `Published2.HyperbolicGluing`: ideal tetrahedra whose faces are paired by isometries.
-/

namespace Published2

open Hyperbolic IdealTetrahedron
open scoped MatrixGroups OnePoint

universe u

/-- A gluing of ideal tetrahedra of hyperbolic 3-space: each tetrahedron has its place in
hyperbolic space, and each face is paired with another one by an isometry. The isometry of the face
`f` carries `f` onto its partner, the vertices going where the bijection `vertexMap f` says, and it
lays the tetrahedron of `f` on the far side of the partner, so that it meets the tetrahedron there
in the common face only. For three ideal points and their images there is one such isometry: the
face pairings are determined by the places of the tetrahedra.

See more: purcell-hyperbolic-knot-theory p.60
See more: purcell-hyperbolic-knot-theory p.83
Convention: the polyhedra are ideal tetrahedra, finitely many or not; the isometries preserve the orientation and are given by matrices of `SL(2, ℂ)`, which they determine up to sign. -/
structure HyperbolicGluing (τ : Type u) extends TetrahedralGluing τ where
  /-- The ideal vertices of each tetrahedron. -/
  idealVertex : τ → Fin 4 → OnePoint ℂ
  /-- The ideal vertices are those of an ideal tetrahedron. -/
  isIdealTetrahedron : ∀ t, IsIdealTetrahedron (idealSimplex (idealVertex t))
  /-- The isometry, given by a matrix, that carries a face onto its partner. -/
  pairing : τ × Fin 4 → SL(2, ℂ)
  /-- The isometry of a face carries its vertices to those of the partner. -/
  pairing_idealVertex : ∀ f a, a ≠ f.2 →
    moebiusAtInfinity (pairing f) (idealVertex f.1 a) = idealVertex (partner f).1 (vertexMap f a)
  /-- The isometry of a face carries its tetrahedron to the far side of the partner. -/
  image_inter : ∀ f, moebius (pairing f) '' idealSimplex (idealVertex f.1) ∩
    idealSimplex (idealVertex (partner f).1) = face (idealVertex (partner f).1) (partner f).2

end Published2
