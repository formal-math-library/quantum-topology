/-
The projection of a surface-knot, its multiple points and its branch points.
-/
import Canon.SurfaceKnot.Projection

/-!
# Singularities of the projection of a surface-knot

The diagram of a surface-knot is drawn on its projection to `ℝ³`.  In general position the
projection has curves of double points, isolated triple points and isolated branch points, which are
Whitney umbrellas.

## Main definitions

* `Published2.SurfaceDiagram.projection K`: the projection of the surface-knot `K`.
* `Published2.SurfaceDiagram.IsMultiplePoint f p`: `n` points that the map `f` takes to one.
* `Published2.SurfaceDiagram.HasNondegenerateBranchPoints K`: the branch points of the projection
  are Whitney umbrellas.
-/

open scoped Manifold ContDiff

namespace Published2.SurfaceDiagram

/-- A *multiple point* of the map `f`, given by its preimages: `n` different points `p i` that `f`
takes to the same point.  For `n = 2` it is a double point and for `n = 3` a triple point.

See more: kamada-knot-invariants-derived p.8
Convention: for any map and any `n`; the same point may have further preimages. -/
structure IsMultiplePoint {α β : Type*} (f : α → β) {n : ℕ} (p : Fin n → α) : Prop where
  /-- The points are different. -/
  injective : Function.Injective p
  /-- They have one image. -/
  apply_eq : ∀ i j, f (p i) = f (p j)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- The *projection* of the surface-knot `K` to three-space, on which its diagram is drawn: the map
from the surface to `ℝ³` that forgets the last coordinate of `ℝ⁴`.

See more: kamada-knot-invariants-derived p.8
See more: cjkls-quandle-cohomology-state p.9
Convention: the direction of projection is that of the last coordinate. -/
noncomputable def projection (K : SurfaceKnot M) : M → EuclideanSpace ℝ (Fin 3) := K.shadow

/-- The surface-knot `K` has *nondegenerate branch points*: wherever its projection is no immersion
it has a Whitney umbrella, the singularity `(u, v) ↦ (u, v², uv)` up to changes of coordinates.
This is Whitney's condition on the first and second derivatives, that for some `v` in the kernel of
the differential and some `w` the derivative along `w` and the second derivatives along `v, v` and
`v, w` are linearly independent.

Original citation: Whitney, The singularities of a smooth n-manifold in (2n−1)-space.
See more: standard notion (Hasegawa, Honda, Naokawa, Umehara, Yamada, Intrinsic invariants of cross caps,
arXiv:1207.3853, §1 (Introduction) (after Whitney, 1944); Benedetti, Lectures on Differential
Topology, arXiv:1907.10297)
See more: kamada-knot-invariants-derived p.8 -/
def HasNondegenerateBranchPoints (K : SurfaceKnot M) : Prop :=
  ∀ a, ¬ Function.Injective (K.shadowDeriv a) → K.IsWhitneyUmbrella a

end Published2.SurfaceDiagram
