/-
The quiver of an `m`-triangulated quadrilateral and the steps of a flip (Fock and Goncharov).
-/
import Canon.Cluster.TriangulationQuiver
import Canon.Skein.Cluster.FockGoncharov.Seed

/-!
# The quiver of an `m`-triangulated quadrilateral

A quadrilateral `NESW`, its corners in clockwise order, is cut by the diagonal `NS` into the
triangles `NSW` and `SNE`.  Their `m`-triangulations agree on the diagonal, and amalgamation along
it gives the quiver of the quadrilateral.  The flip, which replaces the diagonal by `EW`, is a
sequence of mutations in `m - 1` steps.

## Main definitions

* `Published3.Cluster.QuadVertex m`: the vertices of the quiver.
* `Published3.Cluster.QuadVertex.IsInner`: the vertices that are not frozen.
* `Published3.Cluster.quadMatrix m`, `Published3.Cluster.quadExchange m`: the exponents of its
  quantum torus and its exchange matrix.
* `Published3.Cluster.IsQuadSeed`: seeds with this exchange matrix.
* `Published3.Cluster.flipStep m i`: the vertices at which the step `i` of the flip mutates.
-/

namespace Published3.Cluster

open _root_.Cluster

/-- The **vertices of the `m`-triangulation of a quadrilateral** `NESW` cut along `NS`, without the
four corners.  A vertex is given by its weights `n`, `e`, `s`, `w` at the corners, natural numbers
less than `m` that add up to `m`.  In the triangle `NSW` the weight `e` is `0`, in `SNE` it is `w`,
and on the diagonal both are.

See more: schrader-shapiro-cluster-realization-u p.7; fock-goncharov-moduli-local-systems p.28
Convention: a vertex of either triangle is named by its weights at all four corners, so that the two names of a vertex of the diagonal are the same. -/
@[ext]
structure QuadVertex (m : ℕ) : Type where
  /-- The vertex with the given weights of the four corners. -/
  of ::
  /-- The weight of the corner `N`. -/
  n : ℕ
  /-- The weight of the corner `E`. -/
  e : ℕ
  /-- The weight of the corner `S`. -/
  s : ℕ
  /-- The weight of the corner `W`. -/
  w : ℕ
  /-- The weights add up to `m`, none of them is `m`, and the vertex is in one of the triangles. -/
  valid : n + e + s + w = m ∧ (n < m ∧ e < m ∧ s < m ∧ w < m) ∧ (e = 0 ∨ w = 0)
deriving DecidableEq

namespace QuadVertex

variable {m : ℕ}

/-- The vertices of the triangle `NSW` as vertices of the quadrilateral. -/
def west (p : TriangleVertex m) : QuadVertex m :=
  of p.x 0 p.y p.z (by have := p.valid; omega)

/-- The vertices of the triangle `SNE` as vertices of the quadrilateral. -/
def east (p : TriangleVertex m) : QuadVertex m :=
  of p.y p.z p.x 0 (by have := p.valid; omega)

/-- A quadrilateral has finitely many vertices. -/
instance : Fintype (QuadVertex m) :=
  Fintype.ofSurjective (Sum.elim west east) fun p => by
    have := p.valid
    by_cases h : p.e = 0
    · exact ⟨.inl (.of p.n p.s p.w (by omega)), by ext <;> simp [west, h]⟩
    · exact ⟨.inr (.of p.s p.n p.e (by omega)), by ext <;> simp [east]; omega⟩

/-- The **inner vertices** of the `m`-triangulated quadrilateral `NESW`, those that are on none of
its four sides.  They are not frozen: the quiver can be mutated at them.  As the diagonal is `NS`,
these are the vertices whose weights at `N` and `S` are both positive.

See more: schrader-shapiro-cluster-realization-u p.7; fock-goncharov-moduli-local-systems p.29 -/
def IsInner (p : QuadVertex m) : Prop :=
  0 < p.n ∧ 0 < p.s

instance (p : QuadVertex m) : Decidable p.IsInner := inferInstanceAs (Decidable (_ ∧ _))

end QuadVertex

/-- The exponents in the relations `X p * X r = q ^ (2 ε r p) X r * X p` of the quantum torus of an
`m`-triangulated quadrilateral: the entry at `(p, r)` is the integer `2 ε r p`.  The quiver is the
amalgamation of those of the triangles `NSW` and `SNE` along the diagonal.  A dashed arrow, between
neighbours on a side of the quadrilateral, counts half as much as the others.

See more: schrader-shapiro-cluster-realization-u p.7
Convention: doubled and transposed, as `Cluster.triangleMatrix` is for one triangle. -/
def quadMatrix (m : ℕ) : Matrix (QuadVertex m) (QuadVertex m) ℤ :=
  amalgamate (Sum.elim QuadVertex.west QuadVertex.east)
    (Matrix.fromBlocks (triangleMatrix m) 0 0 (triangleMatrix m))

/-- The **exchange matrix** `ε` of the quiver of an `m`-triangulated quadrilateral: `ε p r` is the
weight of the arrows from `p` to `r` less that of the arrows from `r` to `p`.  If `p` or `r` is an
inner vertex, all these arrows have weight `1` and `ε p r` is an integer.

See more: schrader-shapiro-cluster-realization-u p.7; fock-goncharov-moduli-local-systems p.29
Convention: the arrows along the sides of the quadrilateral, between two frozen vertices, have weight `1 / 2`; Fock and Goncharov leave them out. -/
def quadExchange (m : ℕ) : Matrix (QuadVertex m) (QuadVertex m) ℚ :=
  Matrix.of fun p r => (quadMatrix m r p : ℚ) / 2

/-- A seed of Fock and Goncharov whose basis vectors are numbered by the vertices of the
`m`-triangulated quadrilateral is a **seed of its quiver**: the vectors of the vertices on the sides
are frozen, the multipliers are `1`, and the exchange matrix is that of the quadrilateral, with the
weights `1 / 2` of the dashed arrows between frozen vertices.

See more: schrader-shapiro-cluster-realization-u p.7; fock-goncharov-cluster-ensembles p.5 -/
def IsQuadSeed {m : ℕ} {L : Type*} [AddCommGroup L]
    (s : ClusterEnsemble.LatticeSeed (QuadVertex m) L) : Prop :=
  s.frozen = {p | ¬ p.IsInner} ∧ (∀ p, s.d p = 1) ∧ s.toSeed.ε = quadExchange m

/-- The vertices at which **the step `i` of a flip** mutates, for the flip of the diagonal `NS` of
an `m`-triangulated quadrilateral: the centres of the squares of the rectangle with sides `i` and
`m - i` inscribed in it, the side `m - i` along the diagonal.

See more: schrader-shapiro-cluster-realization-u p.7
Convention: the steps are numbered `1, …, m - 1`; for other `i` the set is empty. -/
def flipStep (m i : ℕ) : Set (QuadVertex m) :=
  {p | ∃ (k : Fin (m - 1)) (a : Fin ((k : ℕ) + 1)) (b : Fin (m - 1 - (k : ℕ))),
    (k : ℕ) + 1 = i ∧ Flip.squareCentre QuadVertex.west QuadVertex.east k a b = p}

end Published3.Cluster
