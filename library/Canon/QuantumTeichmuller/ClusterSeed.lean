/-
The cluster seed of an ideal triangulation and its quantum torus (Fock and Goncharov).
-/
import Canon.QuantumTeichmuller.InnerChekhovFock
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The cluster seed of an ideal triangulation

Fock and Goncharov attach to an ideal triangulation `T` of a surface a seed of a cluster
ensemble: its cluster X-coordinates, the shear coordinates, are indexed by the inner edges of
`T`, and its exchange matrix `ε` is the adjacency matrix of the inner edges, counted clockwise.
The quantum torus of the seed has generators `X i` for the inner edges, with
`X i * X j = q ^ (2 * ε i j) • (X j * X i)`.  A flip of `T` is a mutation of the seed as long as
the flipped edge is not a side of a self-folded triangle, before or after the flip.

## Main definitions

* `FareySet.IdealTriangulation.IsSelfFoldedTriangle`: three cusps span a self-folded triangle.
* `FareySet.IdealTriangulation.exchangeMatrix`: the exchange matrix of the seed of `T`.
* `FareySet.IdealTriangulation.exchangeForm`: the exchange form of the seed of `T`, on the
  lattice of integer weights on the inner edges.  The quantum torus of the seed is the quantum
  torus `Skein.QuantumTorus R q T.exchangeForm` of this form.
* `FareySet.IdealTriangulation.xGen q T i`: the cluster coordinate of the edge `i`, in the skew
  field of fractions `Skein.QuantumTorus.FractionField R q T.exchangeForm` of the quantum torus
  of the seed.
* `FareySet.IdealTriangulation.IsCoordinateChange`: a family of isomorphisms between the
  fraction algebras of the Chekhov–Fock algebras on the inner edges is a family of
  Chekhov–Fock coordinate changes.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The cusps `a`, `b`, `c` span a *self-folded triangle* of the ideal triangulation `T`, a face
two of whose sides are the same edge: they occur in this order counterclockwise, the three sides
`ab`, `bc`, `ca` are lifts of edges, so that the three cusps span a face of the lifted
triangulation, and two of the three sides are lifts of one edge.  These are the lifts of the
triangles of the surface two sides of which are the same arc
(`FareySet.IdealTriangulation.exists_surface_isSelfFoldedTriangle_iff`).

See more: le-quantum-teichmuller-trace-map p.8 -/
def IsSelfFoldedTriangle (T : IdealTriangulation G p cusp ι) (a b c : C) : Prop :=
  sbtw a b c ∧ T.IsEdge s(a, b) ∧ T.IsEdge s(b, c) ∧ T.IsEdge s(c, a) ∧
    (T.label s(a, b) = T.label s(b, c) ∨ T.label s(b, c) = T.label s(c, a) ∨
      T.label s(c, a) = T.label s(a, b))

open scoped Classical in
/-- The *exchange matrix* `ε` of the cluster seed of an ideal triangulation `T`: for inner edges
`i` and `j`, the entry `ε i j` is the number of corners of faces in which `i` comes first
clockwise and `j` second, minus the number of those in which `j` comes first and `i` second,
that is, `-T.adjacency i j`; the entries in the row or the column of a boundary edge are `0`.

For a convex polygon in the plane this is the rule of page 11: `ε i j` is `1` exactly when the
diagonals `i` and `j` share a vertex, no diagonal from it lies between them and `i` comes before `j`
clockwise at this vertex (`FareySet.ClusterSeedSanity.exchangeMatrix_of_isClockwise`).  Formula (44)
on page 28 of the same paper counts clockwise around the triangles instead; this gives the opposite
matrix, that of `FurtherTheory.triangleFeed`.

The corners of all the faces are counted: the two corners of a self-folded triangle between its
folded side and the enclosing loop cancel, so that the row and the column of the folded side
are `0`, as in the face matrix of Lê and the matrix `σ` of Bonahon and Liu.  The signed adjacency
matrix `B(T)` of Fomin, Shapiro and Thurston is `-ε` on the inner edges if there is no self-folded
triangle (`FareySet.SignedAdjacencyTests.signedAdjacency_eq_neg_exchangeMatrix`); otherwise it also
gives the folded sides the rows of the enclosing loops.

See more: fock-goncharov-cluster-ensembles p.11
Convention: the matrix is indexed by all the edges, with zero rows and columns for the boundary edges, which carry no cluster coordinate; on the inner edges it is the adjacency matrix counted clockwise, the opposite of the matrix `σ` of Bonahon and Wong. -/
noncomputable def exchangeMatrix (T : IdealTriangulation G p cusp ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if T.IsInnerEdge i ∧ T.IsInnerEdge j then -T.adjacency i j else 0

variable [Fintype ι]

/-- The *exchange form* of the cluster seed of an ideal triangulation `T`: the biadditive integer
form on the lattice of the seed, the group of integer weights on the inner edges of `T`, given
by the exchange matrix `ε = T.exchangeMatrix`.  Its value on the weights `a` and `b` is the sum
of `ε i j * (a i * b j)` over the pairs of inner edges, so that its value on the basis weights
of two inner edges `i` and `j` is `ε i j`.

See more: fock-goncharov-cluster-ensembles p.11
Convention: the lattice of the seed, the free abelian group generated by the inner edges, is the group of functions from the inner edges to `ℤ`; its basis consists of the weights that are `1` on one inner edge and `0` on the others. -/
noncomputable def exchangeForm (T : IdealTriangulation G p cusp ι) :
    ({i : ι // T.IsInnerEdge i} → ℤ) →+ ({i : ι // T.IsInnerEdge i} → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun b => ∑ i, ∑ j, T.exchangeMatrix i j *
        (Function.extend Subtype.val a 0 i * Function.extend Subtype.val b 0 j))
      (fun b c => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_zero (0 : ι → ℤ), Function.extend_add, add_zero, Pi.add_apply]
        ring))
    (fun a b => by
      ext c
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_zero (0 : ι → ℤ), Function.extend_add, add_zero, Pi.add_apply]
      ring)

open scoped Classical in
/-- The *cluster coordinate* `X i` of the edge of index `i` of the ideal triangulation `T`, the
quantum shear coordinate, as an element of the skew field of fractions of the quantum torus of
the seed of `T`, the quantum torus of the exchange form `T.exchangeForm` over a commutative
domain `R` with a unit `q`: for an inner edge, the image of the basis vector of the quantum
torus attached to the weight that is `1` on `i` and `0` on the other inner edges; for a boundary
edge, which carries no cluster coordinate, the element `1`.

See more: fock-goncharov-cluster-ensembles p.32 ; fock-goncharov-cluster-ensembles p.34
Convention: at a boundary edge, which has no cluster coordinate, the value is `1`; at inner edges `X i * X j = q ^ (2 * ε i j) • (X j * X i)`, `ε = T.exchangeMatrix`. The involution `∗` is a property, no datum: each involution of `R` inverting `q` extends to exactly one antiautomorphism that fixes every `X i`. -/
noncomputable def xGen [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
    (T : IdealTriangulation G p cusp ι) (i : ι) :
    Skein.QuantumTorus.FractionField R q T.exchangeForm :=
  if hi : T.IsInnerEdge i then
    Skein.QuantumTorus.toFractionField _ _
      (Skein.QuantumTorus.e _ _ (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1))
  else 1

/-- The isomorphisms `Θ T T'`, from the fraction algebra on the inner edges of `T'` to that of `T`,
for the ideal triangulations with edges indexed by `ι`, are *coordinate changes of Chekhov and
Fock*.  On a surface without boundary these are the conditions (a), (b), (c) of Theorem 23 of
Bonahon and Liu with their list of cases: `isCoordinateChange_iff_cases`.

* `Θ T T` is the identity and `Θ T T'' = Θ T T' ∘ Θ T' T''`;
* if `α` is a permutation of the indices, `Θ T (T.reindex α)` sends the generator `Y i` of the
  re-indexed triangulation, whose edge `i` is the edge `α i` of `T`, to `Y (α i)`;
* if `T'` is the flip of `T` in the edge `i`, then `Θ T T'` sends `Y i` to `(Y i)⁻¹` and, for every
  other inner edge `h`, with `s = T.adjacency h i`, it sends `Y h` to
  `(1 + κ Y i) (1 + κ ^ 3 Y i) ⋯ (1 + κ ^ (2 s - 1) Y i) Y h` if `s > 0`, to
  `((1 + κ (Y i)⁻¹) ⋯ (1 + κ ^ (2 |s| - 1) (Y i)⁻¹))⁻¹ Y h` if `s < 0` and, if `s = 0`, to `Y h`
  when no corner lies between `i` and `h` and to `Y i * Y h` when one does.

See more: bonahon-liu-quantum-teichmuller-representations p.19 ; hiatt-quantum-traces p.6 ; bonahon-wong-quantum-traces p.7
Convention: `Y h * Y i = κ ^ (2 * σ h i) • (Y i * Y h)`, `σ = T.adjacency`; the factor `1 + κ • Y i` goes to the sides `h` with `Y h * Y i = κ ^ 2 • (Y i * Y h)`, as the relations force if `κ ^ 4 ≠ 1`; only inner edges carry generators; `σ h i = 0` with a corner: two adjacent sides are `h`, Cases 3, 3', 5, 5'. -/
def IsCoordinateChange [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (κ : Rˣ)
    (Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ) : Prop :=
  (∀ (T : IdealTriangulation G p cusp ι) (x : T.InnerFractionAlgebra R κ), Θ T T x = x) ∧
  (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : T''.InnerFractionAlgebra R κ),
    Θ T T'' x = Θ T T' (Θ T' T'' x)) ∧
  (∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i : ι) (hi : T.IsInnerEdge (α i))
    (hi' : (T.reindex α).IsInnerEdge i),
    Θ T (T.reindex α) ((T.reindex α).innerFractionGen κ i hi') = T.innerFractionGen κ (α i) hi) ∧
  ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i),
    T.IsFlip T' i →
    Θ T T' (T'.innerFractionGen κ i hi') = (T.innerFractionGen κ i hi)⁻¹ ∧
    ∀ (h : ι) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h), h ≠ i →
      (0 < T.adjacency h i → Θ T T' (T'.innerFractionGen κ h hh') =
        ((List.range (T.adjacency h i).toNat).map
          fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • T.innerFractionGen κ i hi).prod *
            T.innerFractionGen κ h hh) ∧
      (T.adjacency h i < 0 → Θ T T' (T'.innerFractionGen κ h hh') =
        (((List.range (-T.adjacency h i).toNat).map
          fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • (T.innerFractionGen κ i hi)⁻¹).prod)⁻¹ *
            T.innerFractionGen κ h hh) ∧
      (T.adjacency h i = 0 → T.cornerCount i h = 0 →
        Θ T T' (T'.innerFractionGen κ h hh') = T.innerFractionGen κ h hh) ∧
      (T.adjacency h i = 0 → T.cornerCount i h ≠ 0 →
        Θ T T' (T'.innerFractionGen κ h hh') =
          T.innerFractionGen κ i hi * T.innerFractionGen κ h hh)

end IdealTriangulation

end FareySet
