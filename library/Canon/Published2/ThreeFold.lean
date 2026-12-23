/-
Simple threefold branched coverings and their local form.
-/
import Canon.Manifold3.BranchedCover
import Canon.Topology.BranchedCover.BranchingIndex

/-!
# Simple threefold branched coverings

Every closed orientable 3-manifold is a covering of the 3-sphere with three sheets that is branched
along a knot, where at each point of the knot just two of the three sheets come together.

## Main definitions

* `Published2.ThreeFold.IsSimpleCovering p K`: the map `p` is a simple threefold covering branched
  along `K`.
* `Published2.ThreeFold.IsSplit p K U A B`: over the open set `U` such a covering is a double
  covering `A` branched along `K` beside a single sheet `B`.
-/

open Set TopologicalSpace

namespace Published2.ThreeFold

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- The map `p : M → X` is a *simple threefold branched covering* of the 3-manifold `X` with the
branch set `K`: off `K` it is a covering with three sheets, and over each point of `K` lie two
points, one of branching index `2` and one of branching index `1`.

See more: izmestiev-joswig-branched-coverings-triangulations p.11
See more: ghmjehdm-three-manifolds-as p.3
Convention: any 3-manifold `X` and any branch set `K`, which is locally flat as it has branching indices; the sources have a knot or a link in the 3-sphere and a closed manifold `M`, connected off the branch set. -/
structure IsSimpleCovering (p : M → X) (K : Set X) : Prop where
  /-- Off the branch set the map is a covering with three sheets. -/
  isEvenlyCovered {y : X} (hy : y ∉ K) : IsEvenlyCovered p y (Fin 3)
  /-- Over a point of the branch set lie a point of index `2` and a point of index `1`. -/
  exists_pair {y : X} (hy : y ∈ K) : ∃ a b : M, p ⁻¹' {y} = {a, b} ∧
    HasBranchingIndex ℝ p K a 2 ∧ HasBranchingIndex ℝ p K b 1

/-- Over the open set `U` the map `p : M → X` *splits* into two parts: the preimage of `U` is the
disjoint union of an open set `A`, which is a double covering of `U` branched along `K`, and an open
set `B`, which `p` maps homeomorphically onto `U`.  This is the local form of a simple threefold
covering with the branch set `K`: over a small open set around a point of `K` the singular point, at
which the covering looks like `z ↦ z²`, lies in `A`, and the other, pseudo-singular point in `B`.

See more: izmestiev-joswig-branched-coverings-triangulations p.11
See more: piergallini-bobtcheva-four-dimensional-2 p.38
Original citation: Montesinos, Three-manifolds as 3-fold branched covers of S³.
See more: standard notion (Bobtcheva and Piergallini, Covering moves and Kirby calculus, arXiv:math/0407032, §1
(after Montesinos, 1976))
Convention: the set `U` may be any open set, which need not meet `K`. -/
structure IsSplit (p : M → X) (K : Set X) (U : Opens X) (A B : Opens M) : Prop where
  /-- The two parts are disjoint. -/
  disjoint : Disjoint (A : Set M) B
  /-- The two parts fill the preimage of `U`. -/
  union_eq : (A : Set M) ∪ B = p ⁻¹' U
  /-- The first part is a double covering of `U` branched along `K`. -/
  double : Manifold3.IsDoubleBranchedCover
    (MapsTo.restrict p A U fun _ hx => union_eq.subset (Or.inl hx)) (Subtype.val ⁻¹' K)
  /-- The second part is mapped homeomorphically onto `U`. -/
  single : IsHomeomorph (MapsTo.restrict p B U fun _ hx => union_eq.subset (Or.inr hx))

end Published2.ThreeFold
