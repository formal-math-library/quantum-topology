/-
The Weil–Petersson form of an ideal triangulation on its balanced weights.
-/
import Canon.Skein.BalancedChekhovFock
import Canon.Surface.IdealTriangulation

/-!
# The Weil–Petersson form of an ideal triangulation

An integer weight on the edges of an ideal triangulation is balanced when the three sides of every
face carry weights of even sum.  The corners of the faces define a skew-symmetric integer form on
the lattice of balanced weights.  It is the form of the quantum torus that is called the balanced
Chekhov–Fock algebra of the triangulation.

## Main definitions

* `Published3.weilPeterssonForm T`: the Weil–Petersson form of the ideal triangulation `T`.
-/

namespace Published3

/-- The *Weil–Petersson form* of an ideal triangulation `T` of a surface: the skew-symmetric integer
form on the lattice `Surface.balancedExponents T.side` of the balanced weights on the edges.  Its
value on `k` and `l` is the sum of `k e * l e' * (a e e' - a e' e)` over all pairs of edges, where
`a e e'` is the number of corners of the faces in which turning counterclockwise about the vertex,
inside the face, leads from the edge `e` to the edge `e'`.

It is the form of the balanced Chekhov–Fock algebra `Skein.BalancedChekhovFock R ω T.side`, whose
monomials multiply by `Z ^ k * Z ^ l = ω ^ (k, l) • Z ^ (k + l)`.

See more: korinman-stated-skein-survey p.18 ; bonahon-wong-quantum-traces p.7
Convention: `a e e'` counts corners as Bonahon and Wong count angular sectors, with `e` first counterclockwise about the vertex: these are the pairs `(f, k)` with `T.side f (k + 1) = e` and `T.side f k = e'`, the sides of a face being listed counterclockwise. -/
def weilPeterssonForm {S F E : Type*} [TopologicalSpace S] [Fintype F]
    (T : Surface.IdealTriangulation S F E) :
    Surface.balancedExponents T.side →+ Surface.balancedExponents T.side →+ ℤ :=
  Skein.weilPeterssonForm T.side

end Published3
