/-
Framed surfaces in 4-manifolds and their fundamental group images.
-/
import Canon.Surface.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Solvable

/-!
# Framed embedded surfaces in a 4-manifold

A closed surface in a 4-manifold is locally flat with trivial normal bundle when a neighbourhood
of it is a product with the plane.  For a normal subgroup `N` of the fundamental group of the
manifold it is then a framed embedded `N`-surface when the loops on it lie in `N`, and a framed
embedded `(n)`-surface when `N` is the `n`-th term of the derived series.

## Main definitions

* `TopManifold.IsFramedSurface N S`: the set `S` is a framed embedded `N`-surface.
* `TopManifold.IsFramedDerivedSurface n S`: the set `S` is a framed embedded `(n)`-surface.
* `TopManifold.MeetOnceTransversely S T`: two surfaces meet in exactly one point, transversely.
-/

open Topology

namespace TopManifold

variable {W : Type*} [TopologicalSpace W]

/-- The subset `S` of the space `W` is a **framed embedded `N`-surface**, as an underlying set: it
is a closed connected orientable surface of some genus, its inclusion extends to an open embedding
of `S × ℝ²` in `W`, and the loops on it lie in `N`, that is the image of `π₁(S, x)` in `π₁(W, x)`
is contained in `N x` for every point `x` of `S`.  In a 4-manifold it is locally flat, lies in
the interior and has trivial normal bundle.  The category is the topological one, as a solution
is a compact topological 4-manifold, such as the exterior of a locally flat slice disc.

In a path connected space a normal subgroup of the fundamental group at `x₀` gives a family by
transport along paths.  For this family the sets so described are exactly the images of oriented
embedded surfaces with trivial normal bundle and a whisker from `x₀` along which the loops land in
the subgroup; each orientation and each whisker then serves.

See more: cot-knot-concordance-whitney p.52
See more: cot-knot-concordance-whitney p.51
See more: cot-knot-concordance-whitney p.49
See more: chl-knot-concordance-higher p.19
Convention: a predicate on subsets: `S` is an image of a framed embedded `N`-surface, connected (one base point). Topological: `W` any space, open embedding of `S×ℝ²` (locally flat; smooth included). For normal `N` carried along paths (others allowed) any orientation and whisker serves, so none is chosen. -/
def IsFramedSurface (N : ∀ x : W, Subgroup (FundamentalGroup W x)) (S : Set W) : Prop :=
  (∃ g : ℕ, Surface.IsOfType S g 0 0) ∧
    (∃ ν : S × EuclideanSpace ℝ (Fin 2) → W, IsOpenEmbedding ν ∧ ∀ s : S, ν (s, 0) = s) ∧
      ∀ x : S, (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, W)) x).range ≤
        N x

/-- The subset `S` of the space `W` is a **framed embedded `(n)`-surface**, as an underlying set:
a framed embedded `N`-surface for `N = π₁(W)^(n)`, the `n`-th term of the derived series of the
fundamental group of `W`.  These are exactly the images of oriented embedded surfaces with trivial
normal bundle and a whisker from some base point, whose loops land in that derived subgroup.

See more: cot-knot-concordance-whitney p.55
See more: cot-knot-concordance-whitney p.51
See more: chl-knot-concordance-higher p.19
Convention: a predicate on subsets: `S` is an image of a framed embedded `(n)`-surface. Derived subgroups are normal and natural along paths, so any orientation and any whisker serves and none is chosen. Topological: `W` any space, locally flat (smooth included); embedded only, as solutions use. -/
def IsFramedDerivedSurface (n : ℕ) (S : Set W) : Prop :=
  IsFramedSurface (fun x => derivedSeries (FundamentalGroup W x) n) S

/-- The subsets `S` and `T` of the space `W` **meet transversely in exactly one point**: their
intersection is a single point `p`, and some chart of `W` at `p` onto an open subset of `ℝ⁴`
carries `S` onto the plane of the first two coordinates and `T` onto that of the last two.

See more: standard textbooks
Convention: no sign is attached to the point: it is positive once one of two orientable connected surfaces is given the orientation that makes it so. -/
def MeetOnceTransversely (S T : Set W) : Prop :=
  ∃ p : W, S ∩ T = {p} ∧ ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 4)),
    p ∈ Φ.source ∧
      Φ '' (Φ.source ∩ S) = Φ.target ∩ {y | y 2 = 0 ∧ y 3 = 0} ∧
      Φ '' (Φ.source ∩ T) = Φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0}

end TopManifold
