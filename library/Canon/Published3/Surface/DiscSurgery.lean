/-
Surgery of a surface in a 3-manifold along a disc.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Surgery along a disc

A surface in a 3-manifold is simplified by surgery along a disc that meets it in its boundary
circle: a band around the circle is removed from the surface and replaced by two parallel copies of
the disc.

## Main definitions

* `Published3.IsSurgeryAlongDisc S D S'`: the surface `S'` is the result of surgery of the surface
  `S` along the disc `D`.
-/

open Set Topology

namespace Published3

/-- The subset `S'` of the 3-manifold `M` is the result of **surgery** of the surface `S` along the
embedded disc `D`.  The map `e` is a product neighbourhood of the disc, of which `D × [-1, 1]` is
the thickened disc: it carries the unit disc at height zero onto `D`, and in it `S` is the cylinder
over the unit circle.  The open band of `S` between the heights `-1` and `1` is removed, and the two
discs at these heights are attached.

See more: purcell-hyperbolic-knot-theory p.162
Convention: surfaces are subsets, up to homeomorphisms of `M`: the corners along the two circles are not smoothed. -/
def IsSurgeryAlongDisc {M : Type*} [TopologicalSpace M] (S D S' : Set M) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 2) × ℝ → M, IsOpenEmbedding e ∧ (∀ q, e q ∈ S ↔ ‖q.1‖ = 1) ∧
    D = e '' {q | ‖q.1‖ ≤ 1 ∧ q.2 = 0} ∧
    S' = S \ e '' {q | |q.2| < 1} ∪ e '' {q | ‖q.1‖ ≤ 1 ∧ |q.2| = 1}

end Published3
