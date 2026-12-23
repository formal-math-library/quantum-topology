/-
The Chekhov–Fock algebra on the inner edges of a triangulation of a marked surface.
-/
import Canon.QuantumTeichmuller.ChekhovFock

/-!
# The Chekhov–Fock algebra on the inner edges

On a surface with boundary, the edges of an ideal triangulation are of two kinds: the boundary
edges, which lie in the boundary of the surface, and the inner edges.  Shear coordinates, and
the cluster coordinates of Fock and Goncharov, are attached to the inner edges only, and the
Chekhov–Fock algebra of a triangulated marked surface has one generator for every inner edge.
It is the quantum torus of the restriction of the edge form to the weights carried by the inner
edges.  Two normalisations of the quantum parameter are in use.  For Chekhov and Fock, Bonahon
and Wong, and Liu the generators satisfy `X i * X j = q ^ (2 * σ i j) • (X j * X i)`, with the
adjacency matrix `σ`.  Lê writes the relations with the face matrix `Q = -σ`, as
`Y a * Y b = q ^ (-4 * Q a b) • (Y b * Y a)`.

On the Farey set, a pair of cusps is a boundary arc when one of the two arcs of the circle
between them contains no cusp.

## Main definitions

* `FareySet.IdealTriangulation.IsInnerEdge`: the edge of a given index is not in the boundary.
* `FareySet.IdealTriangulation.edgeFormInner`: the edge form on weights on the inner edges.
* `FareySet.IdealTriangulation.InnerChekhovFock R q T`: the Chekhov–Fock algebra on the inner
  edges, with `X i * X j = q ^ (2 * σ i j) • (X j * X i)`.
* `FareySet.IdealTriangulation.InnerFractionAlgebra R q T`: its skew field of fractions.
* `FareySet.IdealTriangulation.innerFractionGen q T i hi`: the generator of an inner edge in
  that skew field.
* `FareySet.IdealTriangulation.MarkedChekhovFock R q T`: the Chekhov–Fock algebra of Lê, with
  `Y a * Y b = q ^ (-4 * Q a b) • (Y b * Y a)`.
* `FareySet.IdealTriangulation.MarkedFractionAlgebra R q T`: its skew field of fractions.
* `FareySet.IdealTriangulation.markedFractionGen q T i hi`: the generator of an inner edge in
  that skew field.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The edge of index `i` of the ideal triangulation `T` is an *inner edge*: it does not lie in
the boundary of the surface.  On the Farey set this says that every lift of the edge has cusps
on both sides: whenever the pair `{a, b}` is a lift, some cusp lies strictly between `a` and `b`
(and then, exchanging `a` and `b`, some cusp lies strictly between `b` and `a`).  The other
edges are the boundary edges.

See more: le-quantum-teichmuller-trace-map p.10 ; le-quantum-teichmuller-trace-map p.8 -/
def IsInnerEdge (T : IdealTriangulation G p cusp ι) (i : ι) : Prop :=
  ∀ a b : C, T.label s(a, b) = some i → ∃ c : C, sbtw a c b

variable [Fintype ι]

noncomputable section

/-- The *edge form on the inner edges* of an ideal triangulation `T`: the biadditive integer
form on weights on the inner edges whose matrix is the submatrix of `σ = T.adjacency` with rows
and columns the inner edges.  It is the edge form of `T` applied to the extensions by zero of
the two weights. -/
def edgeFormInner (T : IdealTriangulation G p cusp ι) :
    ({i : ι // T.IsInnerEdge i} → ℤ) →+ ({i : ι // T.IsInnerEdge i} → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun b => T.edgeForm (Function.extend Subtype.val a 0) (Function.extend Subtype.val b 0))
      (fun b c => by rw [← map_add, ← Function.extend_add, add_zero]))
    (fun a b => by
      ext c
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [← AddMonoidHom.add_apply, ← map_add, ← Function.extend_add, add_zero])

/-- The *Chekhov–Fock algebra on the inner edges* of an ideal triangulation `T`, over a
commutative ring `R` with a unit `q`, in the normalisation of Chekhov and Fock, Bonahon and
Wong, and Liu: the quantum torus, at the unit `q`, of the lattice of integer weights on the
inner edges with the edge form on the inner edges.  It has an invertible generator `X i` for
every inner edge `i`, with `X i * X j = q ^ (2 * σ i j) • (X j * X i)` for `σ = T.adjacency`,
and no generator for the boundary edges.  For a surface without boundary every edge is an inner
edge and it is the Chekhov–Fock algebra `T.ChekhovFock R q`.

See more: bonahon-liu-quantum-teichmuller-representations p.6
Convention: on a surface without boundary every edge is an inner edge and this is the Chekhov–Fock algebra of Bonahon and Liu; on a surface with boundary the boundary edges carry no generator; the basis vector `e k` of a weight `k` on the inner edges is the Weyl ordered monomial of exponents `k`. -/
abbrev InnerChekhovFock (R : Type*) [CommRing R] (q : Rˣ) (T : IdealTriangulation G p cusp ι) :
    Type _ :=
  Skein.QuantumTorus R q T.edgeFormInner

/-- The generator `X i` of the Chekhov–Fock algebra on the inner edges of the triangulation `T`
attached to the inner edge of index `i`: the basis vector of the quantum torus attached to the
weight that is `1` on `i` and `0` on the other inner edges. -/
def InnerChekhovFock.gen [DecidableEq ι] {R : Type*} [CommRing R] (q : Rˣ)
    (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i) : T.InnerChekhovFock R q :=
  Skein.QuantumTorus.e _ _ (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)

/-- The *fraction algebra on the inner edges* of an ideal triangulation `T`, over a commutative
domain `R` with a unit `q`: the skew field of fractions of the Chekhov–Fock algebra on the inner
edges `T.InnerChekhovFock R q`, the division algebra of the non-commutative rational fractions
in the generators `X i` of the inner edges, subject to
`X i * X j = q ^ (2 * σ i j) • (X j * X i)` with `σ = T.adjacency`.  It is a division ring and
an `R`-algebra.

See more: bonahon-liu-quantum-teichmuller-representations p.18 ; hiatt-quantum-traces p.5
Convention: on a surface without boundary every edge is an inner edge and this is the fraction algebra of the Chekhov–Fock algebra of Bonahon and Liu; on a surface with boundary the boundary edges carry no generator. -/
def InnerFractionAlgebra (R : Type*) [CommRing R] [IsDomain R] (q : Rˣ)
    (T : IdealTriangulation G p cusp ι) : Type _ :=
  OreLocalization (nonZeroDivisors (T.InnerChekhovFock R q)) (T.InnerChekhovFock R q)
deriving DivisionRing, Algebra R

/-- The generator `X i` attached to the inner edge of index `i`, as an element of the fraction
algebra on the inner edges of the triangulation `T`: the image of `InnerChekhovFock.gen q T i hi`
under the embedding of the algebra into its skew field of fractions.

See more: bonahon-liu-quantum-teichmuller-representations p.18 ; hiatt-quantum-traces p.5
Convention: the generator is attached to an inner edge, given with the proof that it is one; on a surface without boundary every edge is an inner edge. -/
def innerFractionGen [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R]
    (q : Rˣ) (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i) :
    T.InnerFractionAlgebra R q :=
  Skein.QuantumTorus.toFractionField _ _ (InnerChekhovFock.gen q T i hi)

/-- The *Chekhov–Fock algebra of a triangulated marked surface* in the normalisation of Lê, his
`Y⁽²⁾(Δ)`: for an ideal triangulation `T`, a commutative ring `R` and a unit `q`, the quantum
torus with an invertible generator `Y a` for every inner edge `a` of `T`, no generator for the
boundary edges, and the relations `Y a * Y b = q ^ (-4 * Q a b) • (Y b * Y a)`.  Here `Q` is the
face matrix of `T`: a face with sides `a`, `b`, `c` in counterclockwise order contributes `1` to
`Q a b`, `Q b c` and `Q c a` and `-1` to the transposed entries, so that `Q = -σ` for the
adjacency matrix `σ = T.adjacency` and the relations read
`Y a * Y b = q ^ (4 * σ a b) • (Y b * Y a)`.  It is the quantum torus, at the unit `q ^ 2`, of
the lattice of integer weights on the inner edges with the edge form on the inner edges.

See more: le-quantum-teichmuller-trace-map p.17
Convention: the relations are `Y a * Y b = q ^ (-4 * Q a b) • (Y b * Y a)` with the face matrix `Q = -σ`, `σ = T.adjacency`, restricted to the inner edges; the basis vector `e k` of a weight `k` on the inner edges is the Weyl ordered monomial of exponents `k`. -/
abbrev MarkedChekhovFock (R : Type*) [CommRing R] (q : Rˣ) (T : IdealTriangulation G p cusp ι) :
    Type _ :=
  Skein.QuantumTorus R (q ^ 2) T.edgeFormInner

/-- The generator `Y a` of the Chekhov–Fock algebra of Lê of the triangulation `T` attached to
the inner edge of index `i`: the basis vector of the quantum torus attached to the weight that
is `1` on `i` and `0` on the other inner edges. -/
def MarkedChekhovFock.gen [DecidableEq ι] {R : Type*} [CommRing R] (q : Rˣ)
    (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i) : T.MarkedChekhovFock R q :=
  Skein.QuantumTorus.e _ _ (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)

/-- The skew field of fractions `Ỹ⁽²⁾(Δ)` of the Chekhov–Fock algebra of Lê of an ideal
triangulation `T`, over a commutative domain `R` with a unit `q`: the skew field of fractions of
the quantum torus `T.MarkedChekhovFock R q`, which is a two-sided Ore domain.  It is a division
ring and an `R`-algebra.

See more: le-quantum-teichmuller-trace-map p.17 ; le-quantum-teichmuller-trace-map p.2
Convention: the skew field of the quantum torus with the relations `Y a * Y b = q ^ (-4 * Q a b) • (Y b * Y a)`, with the face matrix `Q = -σ`, `σ = T.adjacency`, restricted to the inner edges. -/
def MarkedFractionAlgebra (R : Type*) [CommRing R] [IsDomain R] (q : Rˣ)
    (T : IdealTriangulation G p cusp ι) : Type _ :=
  OreLocalization (nonZeroDivisors (T.MarkedChekhovFock R q)) (T.MarkedChekhovFock R q)
deriving DivisionRing, Algebra R

/-- The generator `Y a` attached to the inner edge of index `i`, as an element of the skew field
of fractions of the Chekhov–Fock algebra of Lê of the triangulation `T`: the image of
`MarkedChekhovFock.gen q T i hi` under the embedding of the algebra into its skew field of
fractions.

See more: le-quantum-teichmuller-trace-map p.17
Convention: the generator is attached to an inner edge, given with the proof that it is one; the boundary edges have no generator. -/
def markedFractionGen [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R]
    (q : Rˣ) (T : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i) :
    T.MarkedFractionAlgebra R q :=
  Skein.QuantumTorus.toFractionField _ _ (MarkedChekhovFock.gen q T i hi)

end

end IdealTriangulation

end FareySet
