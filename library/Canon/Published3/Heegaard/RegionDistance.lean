import Canon.CombinatorialMap.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distance and badness of the regions of a Heegaard diagram

Let all regions of a pointed Heegaard diagram be discs. Then the two families of curves, the lower
curves `α` and the upper curves `β`, cut the surface into the cells of a combinatorial map: its
vertices are the crossings, its edges the arcs between neighbouring crossings and its faces the
regions. The algorithm of Sarkar and Wang, which makes the diagram nice, measures its progress by
two numbers of each region, its distance from the basepoint and its badness.

## Main definitions

* `Published3.Heegaard.regionDistance M β W f`: the distance of the region `f` from the regions
  in `W`.
* `Published3.Heegaard.IsBadRegion M f`: the region `f` is neither a bigon nor a square.
* `Published3.Heegaard.badness M f`: the badness `n - 2` of a region with `2n` sides.
-/

namespace Published3.Heegaard

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- The graph on the regions in which two different regions are joined when an arc of `β` has one
of them on either side. -/
def crossingGraph (β : Set E) : SimpleGraph F :=
  SimpleGraph.fromRel fun f f' => ∃ d, M.edge d ∈ β ∧ M.face d = f ∧ M.face (M.flip d) = f'

/-- The *distance* of the region `f` in a pointed Heegaard diagram whose regions are discs: the
least number of crossings with the `β` curves of a path on the surface that leads from a basepoint
to `f` and meets no `α` curve.

The diagram is given by the cell decomposition `M` of the surface, with the regions as its faces,
by the set `β` of those edges that lie on `β` curves, and by the set `W` of the regions that hold
a basepoint. So the distance is the least number of edges of `β` that are crossed one after the
other on the way from a region in `W` to `f`; it is `⊤` when there is no such way.

See more: sarkar-wang-algorithm-heegaard-floer p.10 ; sarkar-wang-algorithm-heegaard-floer p.16
Convention: paths are counted on the cell decomposition, by the regions that they run through; the definition is for any cell decomposition and any sets of edges and faces, with value infinity where no path exists, which does not occur in a Heegaard diagram. -/
noncomputable def regionDistance (β : Set E) (W : Set F) (f : F) : ℕ∞ :=
  ⨅ w ∈ W, (crossingGraph M β).edist w f

/-- The number of sides of a face: the number of edges in the walk around it, so that an edge with
the face on both sides counts twice. It is also the number of the corners of the face. -/
noncomputable def sideCount (f : F) : ℕ :=
  Nat.card {d // M.face d = f}

/-- The region `f` is *bad*: it is neither a bigon nor a square, that is, its number of sides is
neither two nor four.

See more: sarkar-wang-algorithm-heegaard-floer p.9
Convention: the regions are discs, the faces of the cell decomposition that the curves make; a region with a basepoint may be bad. -/
def IsBadRegion (f : F) : Prop :=
  sideCount M f ≠ 2 ∧ sideCount M f ≠ 4

/-- The *badness* of a region: `n - 2` for a region with `2n` sides, and zero for a bigon.

See more: sarkar-wang-algorithm-heegaard-floer p.10
Convention: the regions of a Heegaard diagram have an even number of sides, half of them on each family of curves; for an odd number the half is rounded down. -/
noncomputable def badness (f : F) : ℕ :=
  sideCount M f / 2 - 2

end Published3.Heegaard
