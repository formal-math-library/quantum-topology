/-
The quantum torus of the square roots of the shear coordinates of a triangulated marked surface.
-/
import Canon.QuantumTeichmuller.InnerChekhovFock

/-!
# The quantum torus `Y(Δ)` of a triangulated marked surface

For a triangulation `Δ` of a marked surface, Lê's quantum torus `Y(Δ)` has an invertible
generator `y a` for every inner edge `a`, with `y a * y b = q ^ (-Q a b) • (y b * y a)` for the
face matrix `Q` of the triangulation, over a ground ring containing `q ^ (1 / 8)`.  The squares
of the generators generate the Chekhov–Fock algebra `T.MarkedChekhovFock`.

## Main definitions

* `FareySet.IdealTriangulation.ShearQuantumTorus R r T`: the quantum torus `Y(Δ)` of the
  triangulation `T`, over a commutative ring `R` with a unit `r` in the place of `q ^ (1 / 8)`.
* `FareySet.IdealTriangulation.ShearQuantumTorus.monomial r T k`: the normalized monomial `y ^ k`
  of a weight `k` on the inner edges.
* `FareySet.IdealTriangulation.ShearQuantumTorus.gen r T i hi`: the generator `y i` of an inner
  edge.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

noncomputable section

/-- The quantum torus `Y(Δ)` of a triangulated marked surface: for an ideal triangulation `T`, a
commutative ring `R` and a unit `r` of `R` in the place of `q ^ (1 / 8)`, so that `q = r ^ 8`, the
`R`-algebra with an invertible generator `y a` for every inner edge `a` of `T`, no generator for
the boundary edges, and the relations `y a * y b = q ^ (-Q a b) • (y b * y a)`.  Here `Q` is the
face matrix of `T` restricted to the inner edges: a face with sides `a`, `b`, `c` in
counterclockwise order contributes `1` to `Q a b`, `Q b c` and `Q c a` and `-1` to the transposed
entries, so that `Q = -σ` for the adjacency matrix `σ = T.adjacency`.  It is the Chekhov–Fock
algebra on the inner edges `T.InnerChekhovFock R (r ^ 4)`, the quantum torus at the unit
`q ^ (1 / 2) = r ^ 4` of the lattice of integer weights on the inner edges with the edge form.
Its basis vector of a weight `k` is the normalized monomial `y ^ k`, the Weyl ordered product of
the powers `(y a) ^ (k a)`.

See more: le-quantum-teichmuller-trace-map p.17
Convention: `R` is any commutative ring with a unit `r`; the source takes the Laurent polynomials in `r = q ^ (1 / 8)` over the integers. The relations read `y a * y b = (r ^ 8) ^ (σ a b) • (y b * y a)` with `σ = T.adjacency = -Q` on the inner edges. -/
def ShearQuantumTorus (R : Type*) [CommRing R] (r : Rˣ) (T : IdealTriangulation G p cusp ι) :
    Type _ :=
  T.InnerChekhovFock R (r ^ 4)
deriving Ring, Algebra R

/-- The normalized monomial `y ^ k` of the quantum torus `Y(Δ)` of the triangulation `T`, for an
integer weight `k` on the inner edges: the basis vector of the weight `k`, the Weyl ordered
product of the powers `(y a) ^ (k a)` of the generators. -/
def ShearQuantumTorus.monomial {R : Type*} [CommRing R] (r : Rˣ) (T : IdealTriangulation G p cusp ι)
    (k : {i : ι // T.IsInnerEdge i} → ℤ) : T.ShearQuantumTorus R r :=
  Skein.QuantumTorus.e (r ^ 4) T.edgeFormInner k

/-- The generator `y a` of the quantum torus `Y(Δ)` of the triangulation `T` attached to the
inner edge of index `i`: the normalized monomial of the weight that is `1` on `i` and `0` on the
other inner edges. -/
def ShearQuantumTorus.gen [DecidableEq ι] {R : Type*} [CommRing R] (r : Rˣ)
    (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i) : T.ShearQuantumTorus R r :=
  ShearQuantumTorus.monomial r T (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)

end

end IdealTriangulation

end FareySet
