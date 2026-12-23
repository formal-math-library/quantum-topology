import Canon.Skein.QuantumTorus
import Canon.Skein.WeylOrdering
import Canon.Surface.IdealTriangulation.EdgeForm
import Canon.Surface.IdealTriangulation.Balanced
import Canon.Lemmas.Skein.QuantumTorusLattice

/-!
# The Chekhov–Fock algebra and its balanced subalgebra

Let finitely many triangles, indexed by `F`, have their sides labelled by edges in `E` through
`side : F → Fin 3 → E`, as the faces of an ideal triangulation `T` of a punctured surface are by
`T.side`. The Chekhov–Fock algebra of this labelling is the quantum torus on the lattice
`E → ℤ` of integer weights on the edges, for the edge form `σ = Surface.edgeForm side`. It has a
unit `Z i` for every edge, with `Z i * Z j = q ^ (2 * σ i j) • (Z j * Z i)`, and a basis of
monomials `[Z ^ k]`, `k : E → ℤ`, normalised by the Weyl quantum ordering.

## Main definitions

* `Skein.ChekhovFock R q side`: the Chekhov–Fock algebra with parameter `q`.
* `Skein.ChekhovFock.monomial q side k`: the Weyl ordered monomial with exponent `k`.
* `Skein.ChekhovFock.gen q side i`: the generator attached to the edge `i`, a unit.
* `Skein.ChekhovFock.balanced ω side`: the subalgebra spanned by the balanced monomials, the
  square root (balanced) Chekhov–Fock algebra.
* `Skein.ChekhovFock.squareHom ω side`: the embedding of the algebra with parameter `ω ^ 4` into
  the algebra with parameter `ω`, sending every generator to the square of the generator of the
  same edge.
-/

namespace Skein

variable {F E : Type*} [Fintype F]

set_option backward.inferInstanceAs.wrap false in
/-- The *Chekhov–Fock algebra* of a labelling `side : F → Fin 3 → E` of the sides of finitely
many triangles by edges, over a commutative ring `R` with a unit `q`: the quantum torus on the
lattice `E → ℤ` of integer weights on the edges with the edge form `σ = Surface.edgeForm side`.
For an ideal triangulation `T` it is taken at `side = T.side`.

The labelling lists the three sides of every triangle counterclockwise, which is how
`Surface.IdealTriangulation` lists the sides of a face of an oriented surface. For one triangle
`f` with three different edges the generators then satisfy `Z (side f (k + 1)) * Z (side f k) =
q ^ 2 • (Z (side f k) * Z (side f (k + 1)))`; in a clockwise numbering `1, 2, 3` of its sides
these are `X₁ X₂ = q² X₂ X₁`, `X₂ X₃ = q² X₃ X₂`, `X₃ X₁ = q² X₁ X₃`. Listing the sides clockwise
instead gives the algebra with `q⁻¹` in place of `q`.

The algebra is spanned by the monomials `ChekhovFock.monomial q side k`, `k : E → ℤ`, with
`monomial k * monomial l = q ^ σ k l • monomial (k + l)`. The monomials of the basis weights are
the generators `ChekhovFock.gen q side i` of the edges; they are units and satisfy
`gen i * gen j = q ^ (2 * σ i j) • (gen j * gen i)`. With finitely many edges, as in the
sources, the generators and their inverses generate the algebra; the definition is kept as it
stands for infinitely many edges.

See more: bonahon-wong-quantum-traces p.7; bonahon-wong-representations-II p.4
Convention: `side f 0, side f 1, side f 2` list the sides of a triangle counterclockwise, so a clockwise numbering `1, 2, 3` has `X₁ X₂ = q² X₂ X₁`; `q` is the unit of `X i * X j = q ^ (2 * σ i j) • (X j * X i)`, and the algebra with generators `Z i` and parameter `ω` is the case `q = ω`. -/
@[implicit_reducible]
def ChekhovFock (R : Type*) [CommRing R] (q : Rˣ) (side : F → Fin 3 → E) : Type _ :=
  QuantumTorus R q (Surface.edgeForm side)
deriving Ring, Algebra R

namespace ChekhovFock

variable {R : Type*} [CommRing R]

/-- The generator of the Chekhov–Fock algebra attached to the edge `i`, as a unit of the algebra:
the monomial whose exponent is `1` at `i` and `0` at the other edges.

See more: bonahon-wong-quantum-traces p.7; bonahon-wong-representations-II p.4 -/
noncomputable def gen [DecidableEq E] (q : Rˣ) (side : F → Fin 3 → E) (i : E) :
    (ChekhovFock R q side)ˣ :=
  QuantumTorus.eUnit _ _ (Pi.single i 1)

open Classical in
/-- The monomial of the Chekhov–Fock algebra with exponent `k : E → ℤ`, in its Weyl quantum
ordering. For finitely many edges, listed in some order as `i 0, …, i (n - 1)`, and generators
`Z j = gen q side j`, it is the Weyl quantum ordering of the product
`Z (i 0) ^ k (i 0) * ⋯ * Z (i (n - 1)) ^ k (i (n - 1))`, that is, this product multiplied by
`q ^ (-∑ u < v, k (i u) * k (i v) * σ (i u) (i v))`, where `σ i j` is the value of the edge form
on the basis weights of the edges `i` and `j`. The result does not depend on the order in which
the edges are listed, and it is the basis vector of the quantum torus attached to the weight `k`
(`Skein.ChekhovFock.monomial_eq_e`). For two edges `i`, `j` with `σ i j = 1` and exponents `m`,
`n` it is `q ^ (-(m * n)) • (Z i ^ m * Z j ^ n)`.

See more: bonahon-wong-representations-II p.6; bonahon-wong-representations-II p.4; bonahon-wong-quantum-traces p.15
Convention: the edges are listed in an arbitrary order, on which the result does not depend; for infinitely many edges, outside the sources, the monomial is the basis vector `e k` of the quantum torus, which is also its value for finitely many edges. -/
noncomputable def monomial (q : Rˣ) (side : F → Fin 3 → E) (k : E → ℤ) : ChekhovFock R q side :=
  if _h : Finite E then
    let i : Fin (Nat.card E) → E := (Finite.equivFin E).symm
    weylOrdering q
      (fun u v => k (i u) * k (i v) *
        Surface.edgeForm side (Pi.single (i u) 1) (Pi.single (i v) 1))
      (fun u => ((gen q side (i u) ^ k (i u) : (ChekhovFock R q side)ˣ) : ChekhovFock R q side))
  else QuantumTorus.e _ _ k

/-- The *balanced* (square root) Chekhov–Fock algebra: the subalgebra of the Chekhov–Fock
algebra with parameter `ω` spanned, as a module, by the monomials whose exponents are balanced,
that is, lie in `Surface.balancedExponents side`: for every triangle the exponents of its three
sides have an even sum.

See more: bonahon-wong-quantum-traces p.8 -/
noncomputable def balanced (ω : Rˣ) (side : F → Fin 3 → E) :
    Subalgebra R (ChekhovFock R ω side) :=
  QuantumTorus.latticeSubalgebra _ _ (Surface.balancedExponents side).toAddSubmonoid

/-- The embedding of the Chekhov–Fock algebra with parameter `ω ^ 4` into the one with parameter
`ω`: the algebra map sending the monomial with exponent `k` to the monomial with exponent
`2 • k`, hence every generator `X i` to the square `Z i ^ 2` of the generator of the same edge.
It is injective, and with finitely many edges its image is the subalgebra generated by the
squares of the generators and of their inverses.

See more: bonahon-wong-quantum-traces p.8 -/
noncomputable def squareHom (ω : Rˣ) (side : F → Fin 3 → E) :
    ChekhovFock R (ω ^ 4) side →ₐ[R] ChekhovFock R ω side :=
  QuantumTorus.lift (fun k => QuantumTorus.e _ _ (2 • k))
    (fun k l => QuantumTorus.e_two_nsmul_mul_e_two_nsmul k l)
    (by rw [smul_zero]; exact QuantumTorus.e_zero)

end ChekhovFock

end Skein
