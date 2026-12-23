/-
Orientations of a topological manifold, with or without boundary, in singular homology.
-/
import Canon.TopManifold.Boundary
import Canon.TopManifold.LocalOrientation

/-!
# Orientations of a manifold

Let `M` be a manifold of dimension `n`, with boundary `∂M`, which may be empty.  An orientation
of `M` is an orientation of its interior `M ∖ ∂M`, a manifold without boundary: a choice of a
local orientation `μ_x`, a generator of the infinite cyclic group
`H_n(M ∖ ∂M | x) = H_n(M ∖ ∂M, M ∖ ∂M ∖ {x})`, at every point `x` of the interior, which is locally
consistent.  Local consistency is tested on balls of charts: every point `x` of the interior has
a neighbourhood identified with `ℝⁿ` by a homeomorphism, and in it an open ball `B` about `x`
with a generator `μ_B` of `H_n(M ∖ ∂M | B)` which is carried to `μ_y` for every point `y` of `B`.
The manifold is orientable when it has an orientation, that is, when the type of its
orientations is nonempty.  When `M` has no boundary the interior is all of `M`.

The groups `H_n(X | A)` are `AlgebraicTopology.homologyAlong ℤ A n`, the relative singular
homology of the pair formed by `X` and the complement of `A`.  The interior is
`TopManifold.manifoldInterior n M`, the set of the points outside the boundary
`TopManifold.boundary n M`; the dimension `n` may be `0`, and then the boundary is empty.

## Main definitions

* `TopManifold.manifoldInterior n M`: the interior `M ∖ ∂M` of `M`.
* `TopManifold.Orientation n M`: the type of orientations of `M`; the manifold `M` is orientable
  when `Nonempty (TopManifold.Orientation n M)`.
-/

open AlgebraicTopology

universe u

namespace TopManifold

/-- The interior `M ∖ ∂M` of the space `M`, seen as a manifold of dimension `n`: the set of the
points of `M` which are not boundary points.  In dimension `0` there is no half-space and no
boundary point, and the interior is all of `M`. -/
def manifoldInterior (n : ℕ) (M : Type*) [TopologicalSpace M] : Set M :=
  {x | ∀ [NeZero n], x ∉ boundary n M}

/-- An **orientation** of the space `M`, seen as a manifold of dimension `n` with boundary
`∂M`: an orientation of the interior `M ∖ ∂M`, which is all of `M` when `M` has no boundary.
It is a function `μ` which assigns to each point `x` of the interior a local orientation `μ_x`
of the interior at `x`, that is, a generator of the infinite cyclic group
`H_n(M ∖ ∂M | x) = H_n(M ∖ ∂M, M ∖ ∂M ∖ {x})`, and which is locally consistent.  Local
consistency asks, for every point `x` of the interior, for a homeomorphism `e` from an open
subset of the interior containing `x` onto `ℝⁿ`, an open ball `B` of radius `r > 0` about `x` in
this copy of `ℝⁿ`, and a generator `μ_B` of the group `H_n(M ∖ ∂M | B)` whose image in
`H_n(M ∖ ∂M | y)` is `μ_y` for every point `y` of `B`.  The maps
`H_n(M ∖ ∂M | B) → H_n(M ∖ ∂M | y)` are induced by the inclusion of the pair
`(M ∖ ∂M, M ∖ ∂M ∖ B)` into the pair `(M ∖ ∂M, M ∖ ∂M ∖ {y})`.

See more: standard textbooks
Convention: M may be any topological space and n any natural number; the boundary is TopManifold.boundary in positive dimension and is empty in dimension 0, where there is no half-space. No manifold hypothesis is imposed, and a space in which some point off the boundary has no neighbourhood homeomorphic to ℝⁿ has no orientation. -/
structure Orientation (n : ℕ) (M : Type u) [TopologicalSpace M] where
  /-- The local orientation `μ_x` at each point `x` of the interior `M ∖ ∂M`. -/
  toFun : ∀ x : ↥(manifoldInterior n M), LocalOrientation ℤ n ↥(manifoldInterior n M) x
  /-- Local consistency: about each point of the interior, the local orientations at the points
  of an open ball `B` of a chart onto `ℝⁿ` are the images of one generator of `H_n(M ∖ ∂M | B)`. -/
  locally_consistent : ∀ x : ↥(manifoldInterior n M),
    ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n M) (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source ∧ e.target = Set.univ ∧ ∃ r : ℝ, 0 < r ∧
        ∃ μB : homologyAlong ℤ (e.symm '' Metric.ball (e x) r) n,
          Submodule.span ℤ {μB} = ⊤ ∧ ∀ y (hy : y ∈ e.symm '' Metric.ball (e x) r),
            (homologyAlong.restrict ℤ (Set.singleton_subset_iff.2 hy) n).hom μB = (toFun y).val

end TopManifold
