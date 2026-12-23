import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyFinite

/-!
# Families of bicollared walls

Surfaces along which a 3-manifold is cut, and their lifts to a covering space, form a family of
disjoint connected subsets with product neighbourhoods, of which only finitely many come near a
given point. Every member of the family, a wall, separates the space locally into two sides.

## Main definitions

* `Published2.BicollaredFamily.IsBicollaredFamily W`: the sets `W i` form a locally finite family
  of disjoint, connected, bicollared subsets.
-/

open Function

namespace Published2.BicollaredFamily

/-- The sets `W i` form a **locally finite family of disjoint connected bicollared subsets** of the
space `X`, called walls: every point of `X` has a neighbourhood that meets only finitely many of
them, and each `W i` is closed and connected and has a bicollar, an open embedding of `W i × ℝ` in
`X` that is the inclusion on `W i × {0}`.

See more: standard notion (Licht, Constructing collars in paracompact Hausdorff spaces and Lipschitz estimates,
arXiv:2308.12365, Section 6 (after Brown, 1962), for bicollared subsets; Ananthakrishna, Conway,
Ergen, Kosanović, Kremer, Nonino, Powell, Ray and Ruppik, Topological manifolds, Definition 6.4;
Cohen, A general theory of relative regular neighborhoods)
Convention: the walls are closed and not empty; each has a bicollar of its own, and bicollars of different walls may meet. -/
structure IsBicollaredFamily {X ι : Type*} [TopologicalSpace X] (W : ι → Set X) : Prop where
  /-- Only finitely many walls come near a given point. -/
  locallyFinite : LocallyFinite W
  /-- Different walls are disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on W)
  /-- The walls are connected. -/
  isConnected (i : ι) : IsConnected (W i)
  /-- The walls are closed and bicollared. -/
  isTwoSided (i : ι) :
    ContinuousMap.IsTwoSided (⟨Subtype.val, continuous_subtype_val⟩ : C(W i, X))

end Published2.BicollaredFamily
