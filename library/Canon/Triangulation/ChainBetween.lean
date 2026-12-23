/-
The cycle of an oriented triangulation and singular chains between cycles.
-/
import Canon.StateSum.ManifoldInvariant

/-!
# Chains between cycles

An orientation of a triangulation, the signs of its top-dimensional simplices, gives the
singular cycle `∑ sign Δ • Δ`, which a map of the triangulated space carries into another
space.  A chain from a chain `y` to a chain `y'` of a space is a singular chain `a` with
`y' = y + ∂a`, a homology between the two.  Between the cycles that represent the fundamental
class of a closed oriented manifold, such chains are the morphisms of the category over which a
cocycle is integrated; between the cycles of the two ends of a manifold with boundary they are
the chains that can represent the manifold.

## Main definitions

* `TriangulationB.Orientation.cycle o ι`: the cycle of the oriented triangulation `o`, carried
  into a space by the map `ι`.
* `AlgebraicTopology.ChainBetween y y'`: the chains from the chain `y` to the chain `y'`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace TriangulationB

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **cycle of an oriented triangulation**, carried into a space: for an
orientation `o`, in dimension `d`, of a triangulation of `Y` and a map `ι` from `Y` to a space
`X`, the integral singular `d`-chain `∑ sign Δ • (ι ∘ Δ)` of `X`, the sum over the `d`-simplices
`Δ` of the triangulation, each taken as a singular simplex of `Y` in the increasing order of its
vertices and composed with `ι`, with its sign as coefficient.  For the identity map it is the
chain `∑ sign Δ • Δ` of `Y` itself.  The signs of an orientation cancel on the faces, so it is a
cycle.

See more: standard textbooks
Convention: the cycle is taken in a space `X` to which the triangulated space is mapped by `ι`, the identity map for the cycle in the triangulated space itself; each simplex is a singular simplex in the increasing order of its vertices; chains are finite integer combinations of singular simplices. -/
noncomputable def Orientation.cycle {T : TriangulationB Y} {d : ℕ} (o : T.Orientation d)
    (ι : C(Y, X)) : (TopCat.toSSet.obj (TopCat.of X)) _⦋d⦌ →₀ ℤ :=
  Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋d⦌)) o.singularChain

end TriangulationB

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- A **chain from the chain `y` to the chain `y'`** of a space `X`, a homology between the
two: an integral singular `(d + 1)`-chain `a` of `X` with `∂a = y' - y`, that is,
`y' = y + ∂a`.  The zero chain goes from `y` to itself, the sum of a chain from `y` to `y'` and
a chain from `y'` to `y''` goes from `y` to `y''`, and the opposite chain goes back.  A chain
that starts at a cycle ends at a cycle, and the chains from the zero chain to itself are the
cycles of the next dimension.  Freed and Quinn integrate a cocycle over a closed oriented
manifold through the category of the cycles that represent its fundamental class, with these
chains as morphisms; when `X` is a manifold with boundary and `y`, `y'` are the cycles of its
incoming and outgoing ends, the chains that represent `X` relative to its boundary are of this
kind.

See more: standard textbooks
Convention: chains are finite integer combinations of singular simplices; `y` and `y'` are any two integral singular chains of one dimension of a space `X`, cycles or not; the law is `∂a = y' - y`, so that the chain runs from `y` to `y'`. -/
structure ChainBetween {d : ℕ} (y y' : (TopCat.toSSet.obj (TopCat.of X)) _⦋d⦌ →₀ ℤ) where
  /-- The singular chain `a` of `X`: a finitely supported integer function on the singular
  `(d + 1)`-simplices of `X`. -/
  chain : (TopCat.toSSet.obj (TopCat.of X)) _⦋d + 1⦌ →₀ ℤ
  /-- The boundary of the chain is the second chain minus the first. -/
  boundary_eq : singularChainBoundary X (d + 1) chain = y' - y

end AlgebraicTopology
