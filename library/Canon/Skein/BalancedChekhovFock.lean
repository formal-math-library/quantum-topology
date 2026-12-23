/-
The balanced Chekhov–Fock algebra as the quantum torus of the lattice of balanced weights.
-/
import Canon.Skein.QuantumTorus
import Canon.Surface.IdealTriangulation.EdgeForm
import Canon.Surface.IdealTriangulation.Balanced

/-!
# The balanced Chekhov–Fock algebra of a triangulated surface

Let finitely many triangles, indexed by `F`, have their sides labelled by edges in `E` through
`side : F → Fin 3 → E`, as the faces of an ideal triangulation `T` of a punctured surface are by
`T.side`.  An integer weight on the edges is balanced when the three sides of every triangle
carry weights of even sum.  The balanced weights form a lattice `K`, and the edge form of the
labelling restricts to an antisymmetric integer form on `K`, the Weil–Petersson form.  The
balanced Chekhov–Fock algebra is the quantum torus of `K` with this form: it has a basis of
monomials `Z ^ k`, one for every balanced weight `k`, and
`Z ^ k * Z ^ l = ω ^ (k, l) • Z ^ (k + l)`.

The same algebra is the subalgebra `Skein.ChekhovFock.balanced ω side` of the Chekhov–Fock
algebra spanned by the monomials with balanced exponents
(`Skein.ChekhovFock.balancedEquiv` in `Canon.Lemmas.Skein.ChekhovFock`).

## Main definitions

* `Skein.weilPeterssonForm side`: the Weil–Petersson form on the balanced weights.
* `Skein.BalancedChekhovFock R ω side`: the balanced Chekhov–Fock algebra with parameter `ω`.
-/

namespace Skein

variable {F E : Type*} [Fintype F]

/-- The *Weil–Petersson form* of a labelling `side : F → Fin 3 → E` of the sides of finitely
many triangles by edges: the biadditive integer form on the balanced weights which is the
restriction of the edge form `Surface.edgeForm side`.  For two balanced weights `k` and `l` its
value is the sum of `k e * l e' * (a e e' - a e' e)` over all pairs of edges, where `a e e'` is
the number of corners of the triangles in which turning counterclockwise about the vertex of
the corner leads from the side on `e` to the side on `e'`. -/
def weilPeterssonForm (side : F → Fin 3 → E) :
    Surface.balancedExponents side →+ Surface.balancedExponents side →+ ℤ :=
  ((Surface.edgeForm side).compl₂ (Surface.balancedExponents side).subtype).comp
    (Surface.balancedExponents side).subtype

set_option backward.inferInstanceAs.wrap false in
/-- The *balanced Chekhov–Fock algebra* `Z_ω(Σ, Δ)` of a labelling `side : F → Fin 3 → E` of the
sides of finitely many triangles by edges, over a commutative ring `R` with a unit `ω`: the
quantum torus `T_ω(K_Δ, (·, ·)^WP)` of the lattice `K_Δ = Surface.balancedExponents side` of
balanced weights on the edges with the Weil–Petersson form `Skein.weilPeterssonForm side`.  For
a triangulated surface `(Σ, Δ)` it is taken at `side = T.side`, where `T` is the ideal
triangulation.

So the algebra has the basis `Z ^ k = QuantumTorus.e ω (weilPeterssonForm side) k`, one vector
for every balanced weight `k`, and the product is
`Z ^ k * Z ^ l = ω ^ (k, l)^WP • Z ^ (k + l)`; in particular `Z ^ 0 = 1` and
`Z ^ k * Z ^ l = ω ^ (2 * (k, l)^WP) • (Z ^ l * Z ^ k)`.

See more: korinman-stated-skein-survey p.18
See more: bonahon-wong-representations-II p.6
See more: bonahon-wong-quantum-traces p.8; korinman-stated-skein-survey p.18 ; bonahon-wong-representations-II p.6 ; bonahon-wong-quantum-traces p.8
Convention: `side f 0, side f 1, side f 2` list the sides of a face counterclockwise, as in `Surface.IdealTriangulation`, and `a e e'` counts the corners in which turning counterclockwise about the vertex, inside the face, leads from `e` to `e'`, that is the pairs `(f, k)` with `side f (k + 1) = e` and `side f k = e'`; the exponent of `ω` in `Z ^ k * Z ^ l` is the form itself, with no factor `1/2`; an edge that is two sides of one face counts twice in the sum for that face. -/
@[implicit_reducible]
def BalancedChekhovFock (R : Type*) [CommRing R] (ω : Rˣ) (side : F → Fin 3 → E) : Type _ :=
  QuantumTorus R ω (weilPeterssonForm side)
deriving Ring, Algebra R

end Skein
