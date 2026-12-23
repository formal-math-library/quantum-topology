/-
The Chekhov–Fock coordinate change isomorphism between two ideal triangulations.
-/
import Canon.QuantumTeichmuller.ClusterSeed

/-!
# The Chekhov–Fock coordinate change isomorphism

The fraction algebras of the Chekhov–Fock algebras of the ideal triangulations of a surface are
compared by the coordinate change isomorphisms `Φ_{T T'}` of Chekhov–Fock, Kashaev and Liu, one
from the fraction algebra of `T'` to that of `T` for every pair of triangulations.  They form
the one family that is compatible with composition, matches the generators when `T'` is a
re-indexing of `T`, and is given by the formulas of Liu when `T'` is a diagonal exchange of `T`.
A single isomorphism is a coordinate change when it is a member of this family.

## Main definitions

* `FareySet.IdealTriangulation.IsChekhovFockCoordinateChange κ T T' φ`: the isomorphism `φ` is
  the Chekhov–Fock coordinate change isomorphism from the fraction algebra of `T'` to that of
  `T`.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

/-- The isomorphism `φ`, from the fraction algebra on the inner edges of the ideal triangulation
`T'` to that of the ideal triangulation `T` of the same surface, is the *Chekhov–Fock coordinate
change isomorphism* `Φ_{T T'}`: it is the member at the pair `(T, T')` of a family `Θ` of
isomorphisms, one for every pair of ideal triangulations with edges indexed by `ι`, that is a
family of Chekhov–Fock coordinate changes.  The conditions on the family, those of
`IsCoordinateChange`, are the composition law `Θ T T'' = Θ T T' ∘ Θ T' T''`, the matching
`Y i ↦ Y (α i)` of the generators when the second triangulation is the first re-indexed by a
permutation `α`, and the formulas of Liu when the second is a diagonal exchange of the first.
For every pair of triangulations exactly one isomorphism is the coordinate change.

See more: hiatt-quantum-traces p.6
See more: bonahon-wong-quantum-traces p.7
See more: bonahon-liu-quantum-teichmuller-representations p.2
Convention: the algebras are the fraction algebras of the Chekhov–Fock algebras on the inner edges, with `X i * X j = κ ^ (2 * σ i j) • (X j * X i)`, `σ = T.adjacency`, over a commutative domain `R` with a unit `κ` in the place of the parameter `q`; on a punctured surface without boundary every edge is an inner edge. -/
def IsChekhovFockCoordinateChange [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (κ : Rˣ)
    (T T' : IdealTriangulation G p cusp ι)
    (φ : T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ) : Prop :=
  ∃ Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
    IsCoordinateChange κ Θ ∧ Θ T T' = φ

end IdealTriangulation

end FareySet
