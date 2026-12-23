import Canon.Geometry.Tetrahedron
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Euclidean tetrahedra given by their edge lengths

Six lengths on the edges of a tetrahedron belong to a tetrahedron in Euclidean space, in the plane
or in Minkowski space. If the faces are proper triangles, the sign of the Cayley–Menger determinant
tells which of the three it is, and in the Euclidean case the determinant is `288` times the square
of the volume.

## Main definitions

* `Published.SixJ.cayleyMengerMatrix l`: the Cayley–Menger matrix of a simplex.
* `Published.SixJ.cayleyMengerDet l`: the Cayley–Menger determinant of a tetrahedron, as a
  polynomial in its six edge lengths.
* `Published.SixJ.IsEuclidean l`: the six lengths are those of a non-degenerate tetrahedron in
  Euclidean space.
-/

namespace Published.SixJ

open Tetrahedron

variable {R : Type*} [CommRing R]

/-- The *Cayley–Menger matrix* of a simplex with `n` vertices and the edge lengths `l a b`: the
matrix of the squares `l a b ^ 2`, bordered by a first row and a first column of ones that meet in
a zero.

See more: taylor-woodward-6j-symbols-u p.16
See more: standard notion (Cayley–Menger matrix)
Convention: the entries are the squared lengths, as in the determinants of Cayley and Menger; the modified matrix of the page has `-l a b ^ 2 / 2` in their place, which divides the determinant by `(-2) ^ (n - 1)`. Lengths are elements of any commutative ring, and `l a b = l b a`, `l a a = 0` is meant. -/
def cayleyMengerMatrix {n : ℕ} (l : Fin n → Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 0 fun _ => 1) fun a => Fin.cons 1 fun b => l a b ^ 2)

/-- The *Cayley–Menger determinant* of a tetrahedron with the edge lengths `l 0, …, l 5`: the
determinant of its Cayley–Menger matrix, a polynomial in the six lengths. It is eight times the
Gram determinant of the three edge vectors at a vertex, and `288` times the square of the volume.

See more: taylor-woodward-6j-symbols-u p.16
See more: standard notion (Cayley–Menger determinant of a tetrahedron)
Convention: edges are numbered by `Tetrahedron.edgeEnds`; the squared lengths are the entries, so that the determinant is `-8` times that of the modified matrix of the page. Lengths are elements of any commutative ring. -/
def cayleyMengerDet (l : Fin 6 → R) : R :=
  (cayleyMengerMatrix
    !![0, l 2, l 1, l 3;
       l 2, 0, l 0, l 4;
       l 1, l 0, 0, l 5;
       l 3, l 4, l 5, 0]).det

/-- Six real numbers on the edges of a tetrahedron are the edge lengths of a *Euclidean*
tetrahedron: there are four points in `ℝ³` with these mutual distances that span a tetrahedron of
positive volume.

See more: roberts-classical-6j-symbols p.2
Convention: edges are numbered by `Tetrahedron.edgeEnds`. -/
def IsEuclidean (l : Fin 6 → ℝ) : Prop :=
  ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
    (∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = l e) ∧ 0 < euclideanVolume p

end Published.SixJ
