/-
The homomorphism of the fundamental group that a simplicial 1-cocycle defines.
-/
import Canon.Published2.SimplicialCocycle
import Canon.Topology.PathTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Homomorphisms from simplicial cocycles

The first cohomology group of a connected space `X` with coefficients in an abelian group `G` is the
group of homomorphisms from the fundamental group to `G`.  The homomorphism of a simplicial cocycle
multiplies its values along a loop.

## Main definition

* `Published3.IsCocycleHom c φ`: the homomorphism `φ` is the one of the simplicial cocycle `c`.
-/

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [DecidableEq E]
  {K : Geometry.SimplicialComplex ℝ E} {G : Type*} [CommGroup G]

/-- Let `K` be a finite simplicial complex in a real vector space.  The homomorphism `φ` from the
fundamental group of its polyhedron to the abelian group `G` is **the one of the simplicial
1-cocycle** `c` with coefficients in `G`: the cocycle extends to a function `F` of all paths of the
polyhedron, which is multiplicative and invariant under homotopies, and `φ` has the values of `F` on
the loops.  Here `F` has the value `c a b` on a path that runs straight along the edge from the
vertex `a` to the vertex `b`.

Original citation: Hatcher, Algebraic Topology, Exercise 5.
See more: standard notion (Morita, Penner, Torelli groups, extended Johnson homomorphisms, and new cycles on
the moduli space of curves, arXiv:math/0602461)
Convention: the coefficients are written multiplicatively; a cocycle has the value `1` on pairs of points that span no edge; the polyhedron has the topology of the ambient space. -/
def IsCocycleHom (c : Published2.SimplicialCocycle K.toPreAbstractSimplicialComplex.addSingletons G)
    {x : K.space} (φ : FundamentalGroup K.space x →* G) : Prop :=
  ∃ F : PathTransport K.space G,
    (∀ (a b : E), {a, b} ∈ K.faces → ∀ (y z : K.space) (γ : Path y z),
      (∀ t : unitInterval, (γ t).1 = AffineMap.lineMap a b (t : ℝ)) → F.toFun γ = c a b) ∧
    ∀ γ : Path x x, φ (.fromPath (.mk γ)) = F.toFun γ

end Published3
