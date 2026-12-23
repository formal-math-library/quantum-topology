import Canon.QuantumTeichmuller.InnerChekhovFock

/-!
# The Chekhov–Fock algebra of Lê over `ℤ[q^{±1/8}]`

Lê works over the ring `ℤ[q^{±1/8}]` of Laurent polynomials in a formal parameter `q^{1/8}`.
His Chekhov–Fock algebra `Y⁽²⁾(Δ)` of a triangulation `Δ` of a marked surface is the quantum
torus over this ring with a generator `Y a` for every inner edge `a` of `Δ` and the relations
`Y a * Y b = q ^ (-4 * Q a b) • (Y b * Y a)`, where `Q` is the face matrix of `Δ`.  This file
defines it as the algebra `FareySet.IdealTriangulation.MarkedChekhovFock` at that ground ring.

## Main definitions

* `FareySet.IdealTriangulation.laurentT n`: the unit `(q^{1/8})^n` of `ℤ[q^{±1/8}]`.
* `FareySet.IdealTriangulation.LaurentChekhovFock T`: the Chekhov–Fock algebra `Y⁽²⁾(Δ)` of Lê
  over `ℤ[q^{±1/8}]`.
* `FareySet.IdealTriangulation.LaurentChekhovFock.gen T i hi`: its generator `Y i`.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

noncomputable section

/-- The unit `(q^{1/8})^n` of the ring `ℤ[q^{±1/8}]`, the ring of Laurent polynomials over `ℤ`
in one variable, which stands for `q^{1/8}`: the `n`-th power of the variable. -/
def laurentT (n : ℤ) : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T n
  inv := LaurentPolynomial.T (-n)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- The *Chekhov–Fock algebra* `Y⁽²⁾(Δ)` of Lê of a triangulation `T` of a marked surface, over
the ground ring `R = ℤ[q^{±1/8}]`: the quantum torus over `R` with an invertible generator `Y a`
for every inner edge `a` of `T`, no generator for the boundary edges, and the relations
`Y a * Y b = q ^ (-4 * Q a b) • (Y b * Y a)`, where `q = (q^{1/8})^8` and `Q` is the face matrix
of `T` restricted to the inner edges.  It is the algebra `T.MarkedChekhovFock R q` for this
ground ring and this `q`.

The surface of Lê is a compact oriented surface `Σ`, which may have boundary, with a finite set
`P` of marked points, and a `P`-triangulation is a maximal family of arcs between marked points.
Here the marked points are the ideal points of `Σ ∖ P`, whose lifts are the cusps of the Farey
set, and the `P`-triangulation is the ideal triangulation `T` of `Σ ∖ P`; the arcs of the
triangulation that lie in the boundary of `Σ` are the edges of `T` with no cusp on one side,
the others are the inner edges.  The ring `ℤ[q^{±1/8}]` is the ring of Laurent polynomials over `ℤ` in a variable
that stands for `q^{1/8}`.  The source describes the algebra also as the subalgebra generated
by the squares `y a ^ 2` in the quantum torus `Y(Δ)` with
`y a * y b = q ^ (-Q a b) • (y b * y a)`; here it is given by its generators and relations.

See more: le-quantum-teichmuller-trace-map p.17
See more: le-quantum-teichmuller-trace-map p.18; le-quantum-teichmuller-trace-map p.17
Convention: a triangulated generalized marked surface `(Σ, P)` is recorded as the ideal triangulation `T` of `Σ ∖ P` on its Farey set; the boundary `P`-arcs are its edges that are not inner (`IsInnerEdge`) and carry no generator; the algebra is given by generators and relations; `Q = -σ` for `σ = T.adjacency`. -/
def LaurentChekhovFock (T : IdealTriangulation G p cusp ι) : Type _ :=
  T.MarkedChekhovFock (LaurentPolynomial ℤ) (laurentT 8)
deriving Ring, Algebra (LaurentPolynomial ℤ)

/-- The generator `Y i` of the Chekhov–Fock algebra of Lê over `ℤ[q^{±1/8}]` attached to the
inner edge of index `i` of the triangulation `T`. -/
def LaurentChekhovFock.gen [DecidableEq ι] (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) : T.LaurentChekhovFock :=
  MarkedChekhovFock.gen (laurentT 8) T i hi

end

end IdealTriangulation

end FareySet
