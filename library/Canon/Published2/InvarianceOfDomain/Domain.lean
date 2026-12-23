/-
Invariance of domain, of dimension and of the boundary, as properties of spaces.
-/
import Canon.TopManifold.Boundary
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens

/-!
# Invariance of domain, of dimension and of the boundary

Brouwer's theorems compare Euclidean spaces, and more generally manifolds, by their open subsets.
Each of them says that these spaces have one of the following properties, which other spaces lack.

## Main definitions

* `Published2.InvarianceOfDomain.HasInvarianceOfDomain X Y`: injective continuous maps from open
  subsets of `X` to `Y` have open images.
* `Published2.InvarianceOfDomain.HaveCommonOpenPiece X Y`: a nonempty open subset of `X` is
  homeomorphic to an open subset of `Y`.
* `Published2.InvarianceOfDomain.HasInvarianceOfBoundary n X Y`: invariance of domain for maps between
  manifolds of dimension `n` with boundary.
-/

open TopologicalSpace

namespace Published2.InvarianceOfDomain

/-- The *domain invariance property* of a pair of spaces `X`, `Y`: whenever `U` is an open subset of
`X` and `h : U → Y` is continuous and injective, the image `h(U)` is an open subset of `Y`.  Brouwer's
theorem on the invariance of domain says that the pair `ℝⁿ`, `ℝⁿ` has this property.

See more: standard notion (the domain invariance property of spaces; J. van Mill, Domain invariance in infinite-dimensional linear spaces)
See more: fnop-foundations-four-manifolds p.10
Convention: a property of two spaces, which the source's theorem states for X = Y = ℝⁿ; the property of one space is the case X = Y. -/
def HasInvarianceOfDomain (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∀ (U : Opens X) (h : C(U, Y)), Function.Injective h → IsOpen (Set.range h)

/-- The spaces `X` and `Y` have a *common open piece*: some nonempty open subset of `X` is
homeomorphic to an open subset of `Y`.  Invariance of dimension is the theorem that `ℝᵐ` and `ℝⁿ`
have a common open piece only for `m = n`.

See more: Brouwer, Beweis der Invarianz der Dimensionenzahl, Math. Ann. 70 (1911) -/
def HaveCommonOpenPiece (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ (U : Opens X) (V : Opens Y), Nonempty U ∧ Nonempty (U ≃ₜ V)

/-- The domain invariance property of a pair of spaces `X`, `Y`, *seen as manifolds of dimension `n`
with boundary*: whenever `U` is an open subset of `X` and `h : U → Y` is continuous and injective,

* `h` sends the interior points of `X` in `U` to interior points of `Y`, and
* if `h` sends the boundary points of `X` in `U` to boundary points of `Y`, then the image `h(U)`
  is an open subset of `Y`.

For the coordinate change from a chart with values in `ℝⁿ` to a chart with values in the half-space
the first part is invariance of the boundary: no point of a manifold is both an interior point and a
boundary point.

Original citation: Lee, Introduction to Topological Manifolds.
See more: Friedl, Algebraic topology I-VI, Proposition 44.2(1); Theorem 50.6; May, A Concise Course in
Algebraic Topology
See more: standard notion (Brouwer's invariance of domain, for topological manifolds with boundary)
Convention: the boundary is the intrinsic one of `TopManifold.boundary`, and the interior points are the others. -/
def HasInvarianceOfBoundary (n : ℕ) [NeZero n] (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] : Prop :=
  ∀ (U : Opens X) (h : C(U, Y)), Function.Injective h →
    (∀ x : U, x.1 ∉ TopManifold.boundary n X → h x ∉ TopManifold.boundary n Y) ∧
      ((∀ x : U, x.1 ∈ TopManifold.boundary n X → h x ∈ TopManifold.boundary n Y) →
        IsOpen (Set.range h))

end Published2.InvarianceOfDomain
