/-
Elevations of subsets of a space to a covering space.
-/
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Elevations to a covering space

Let `S i` be a family of hypersurfaces in a space `X`, which may cross each other, and `E` a
covering space of `X`.  The preimage of a hypersurface falls into components, its elevations to
`E`.  In the universal cover each elevation of a two-sided hypersurface separates `E` into two
half-spaces, and the elevations are then called walls.

## Main definitions

* `Published2.DualTree.Elevation p S`: the elevations of the sets `S i` along the map `p`.
* `Published2.DualTree.Elevation.carrier`: an elevation as a subset of `E`.
-/

namespace Published2.DualTree

variable {X E ι : Type*} [TopologicalSpace E]

/-- An *elevation* of the family of subsets `S i` of `X` along a covering map `p : E → X`: a
component of the preimage of one of the sets `S i`, together with the index `i`.

Original citation: Sageev, Ends of group pairs and non-positively curved cube complexes.
See more: standard notion (Sun, A characterization on separable subgroups of 3-manifold groups,
arXiv:1805.08580, Section 2 (after Sageev, 1995))
Convention: the map and the subsets are arbitrary; two members of the family that are equal have different elevations. -/
def Elevation (p : E → X) (S : ι → Set X) : Type _ :=
  (i : ι) × ConnectedComponents (p ⁻¹' S i)

/-- The subset of the covering space that an elevation consists of.

Original citation: Sageev, Ends of group pairs and non-positively curved cube complexes.
See more: standard notion (Sun, A characterization on separable subgroups of 3-manifold groups,
arXiv:1805.08580, Section 2 (after Sageev, 1995)) -/
def Elevation.carrier {p : E → X} {S : ι → Set X} (w : Elevation p S) : Set E :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {w.2})

end Published2.DualTree
