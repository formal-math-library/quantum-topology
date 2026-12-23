/-
The Muller algebra of a triangulation: the quantum torus of its vertex matrix.
-/
import Canon.Skein.QuantumTorus
import Canon.Surface.IdealTriangulation.VertexMatrix
import Canon.Lemmas.Cluster.TorusModel

/-!
# The Muller algebra `X(Δ)` of a triangulation

For a triangulation `Δ` of a marked surface whose marked points lie on the boundary, Lê's
Muller algebra `X(Δ)` has an invertible generator `X a` for every edge `a`, with
`X a * X b = q ^ P a b • (X b * X a)` for the vertex matrix `P` of the triangulation, over a
ground ring containing `q ^ (1 / 8)`.  It is the quantum torus in which the skein algebra of
the marked surface embeds, each edge going to its generator.

## Main definitions

* `Surface.IdealTriangulation.MullerTorus R r T`: the Muller algebra `X(Δ)` of the ideal
  triangulation `T`, over a commutative ring `R` with a unit `r` in the place of `q ^ (1 / 8)`.
* `Surface.IdealTriangulation.MullerTorus.monomial r T k`: the normalized monomial `X ^ k` of an
  integer weight `k` on the edges.
* `Surface.IdealTriangulation.MullerTorus.gen r T a`: the generator `X a` of an edge.
-/

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E]

noncomputable section

set_option backward.inferInstanceAs.wrap false in
/-- The *Muller algebra* `X(Δ)` of an ideal triangulation `T` all of whose vertices lie on the
boundary of the surface, with finitely many edges: for a commutative ring `R` and a unit `r` of
`R` in the place of `q ^ (1 / 8)`, so that `q = r ^ 8`, the quantum torus of the vertex matrix
`P = T.vertexMatrix` over `R`.  It is the `R`-algebra with an invertible generator `X a` for
every edge `a` of `T`, boundary edges included, and the relations
`X a * X b = q ^ P a b • (X b * X a)`.

It is defined as the quantum torus at the unit `q ^ (1 / 2) = r ^ 4` of the lattice of the
integer weights on the edges with the form `(k, l) ↦ ∑ a b, k a * P a b * l b`: its basis
vector of a weight `k` is the normalized monomial `X ^ k`, the Weyl ordered product of the
powers `(X a) ^ (k a)`, and `X a` is the basis vector of the weight that is `1` at `a` and `0`
at the other edges.  Over a domain it is a two-sided Ore domain, and its skew field of
fractions `X̃(Δ)` is `Skein.QuantumTorus.FractionField`.

See more: le-quantum-teichmuller-trace-map p.11; le-quantum-teichmuller-trace-map p.11
Convention: `R` is any commutative ring with a unit `r`; the source takes the Laurent polynomials in `r = q ^ (1 / 8)` over the integers.  The vertex matrix has the signs of `Surface.IdealTriangulation.vertexMatrix`, and a triangulation with a vertex in the interior of the surface, which the source excludes, gets the quantum torus of that matrix. -/
@[implicit_reducible]
def MullerTorus (R : Type*) [CommRing R] (r : Rˣ) (T : IdealTriangulation S F E) : Type _ :=
  Skein.QuantumTorus R (r ^ 4) (Cluster.TorusModel.form T.vertexMatrix)
deriving Ring, Algebra R

namespace MullerTorus

variable {R : Type*} [CommRing R]

/-- The normalized monomial `X ^ k` of the Muller algebra of the triangulation `T`, for an
integer weight `k` on the edges: the basis vector of the weight `k`, the Weyl ordered product
of the powers `(X a) ^ (k a)` of the generators. -/
def monomial (r : Rˣ) (T : IdealTriangulation S F E) (k : E → ℤ) :
    T.MullerTorus R r :=
  Skein.QuantumTorus.e (r ^ 4) (Cluster.TorusModel.form T.vertexMatrix) k

/-- The generator `X a` of the Muller algebra of the triangulation `T` attached to the edge
`a`: the normalized monomial of the weight that is `1` at `a` and `0` at the other edges. -/
def gen [DecidableEq E] (r : Rˣ) (T : IdealTriangulation S F E) (a : E) :
    T.MullerTorus R r :=
  monomial r T (Pi.single a 1)

end MullerTorus

end

end IdealTriangulation

end Surface
