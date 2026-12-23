/-
Surfaces in a 3-manifold that are dual to an action of its fundamental group on a tree.
-/
import Canon.Combinatorics.SimpleGraph.MetricGraph
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Basic
import Canon.TopManifold.Submanifold
import Canon.Topology.Covering.Galois
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Topology.Order.LocalExtr

/-!
# Surfaces dual to an action on a tree

An action of the fundamental group of a 3-manifold `M` on a tree gives surfaces in `M`: one maps
the universal cover of `M` to the tree, compatibly with the two actions of the fundamental group,
and takes the points that the map sends to the midpoints of the edges.  Stallings and Waldhausen
used these surfaces for splittings of the fundamental group, and Culler and Shalen for the actions
that come from ideal points of character varieties.

The tree is the metric graph of a simple graph `T`, so a point of it is given by its barycentric
coordinates; a point is the midpoint of an edge when one of its coordinates, and then another one,
is `1 / 2`, and it is nearer to the vertex `v` than to the other end of its edge when its
coordinate at `v` is larger than `1 / 2`.

## Main definitions

* `Published.Manifold3.IsDualMap T ρ S F`: `F` is an equivariant map from the universal cover to
  the graph, which crosses the midpoints of the edges exactly over `S`.
* `Published.Manifold3.IsDualSurface T ρ S`: the surface `S` is dual to the action `ρ` on `T`.
-/

namespace Published.Manifold3

variable {M V : Type*} [TopologicalSpace M] {x₀ : M}

/-- The fundamental group of `M`, with loops multiplied in the order in which they are run
through, acts on the graph `T` by automorphisms through `ρ`, and on the universal cover of `M` by
putting loops in front of paths.  A map `F` from the universal cover to the metric graph of `T` is
*dual* to the subset `S` of `M` if it is continuous and equivariant, if the points over `S` are
those that it sends to the midpoints of the edges, and if it crosses these midpoints: every
neighbourhood of a point over `S` contains points whose images are nearer to the one end of the
edge, and points whose images are nearer to the other.

See more: Garden, Tillmann, An invitation to Culler-Shalen theory in arbitrary characteristic,
arXiv:2411.06859, §4.3 (after Culler, Shalen, 1983); Culler and Shalen, Knots with only two strict
essential surfaces, arXiv:math/0404195, Definition 3.6; Culler and Shalen, Volumes of hyperbolic
Haken manifolds, I, 3.1
Convention: T may be any simple graph and ρ any action by automorphisms, where the source has a tree and an action without inversions; the source's map is simplicial or smooth and transverse to the midpoints, here it is continuous and crosses them. -/
structure IsDualMap (T : SimpleGraph V) (ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)) (S : Set M)
    (F : UniversalCover M x₀ → T.MetricGraph) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous F
  /-- The map is equivariant: a loop permutes the coordinates of the image as it permutes the
  vertices. -/
  map_loopTrans : ∀ (g : FundamentalGroup.Concat M x₀) (z : UniversalCover M x₀) (v : V),
    (F (z.loopTrans g)).1 (ρ g v) = (F z).1 v
  /-- The points over `S` are those that go to the midpoints of the edges. -/
  proj_mem_iff : ∀ z, z.proj ∈ S ↔ ∃ v, (F z).1 v = 1 / 2
  /-- The map crosses the midpoints: a coordinate `1 / 2` is not a local maximum. -/
  not_isLocalMax : ∀ z v, (F z).1 v = 1 / 2 → ¬ IsLocalMax (fun y => (F y).1 v) z

/-- Let the fundamental group of a 3-manifold `M` act on a tree `T` through `ρ`.  A properly
embedded two-sided surface `S` in `M` is *dual* to the action if it is the image in `M` of the
preimage of the midpoints of the edges under an equivariant map from the universal cover to `T`
that is transverse to these midpoints.

The surface may be empty or disconnected.  It is not asked to be essential; an essential surface
dual to the action is one that is also an essential system in the sense of
`Manifold3.IsEssentialSystem`.

See more: hara-kitayama-character-varieties-splittings p.2 ;
hara-kitayama-character-varieties-splittings p.24 ; Garden, Tillmann, An invitation to Culler-Shalen
theory in arbitrary characteristic, arXiv:2411.06859, §4.3 (after Culler, Shalen, 1983); Culler and
Shalen, Knots with only two strict essential surfaces, arXiv:math/0404195; Culler and Shalen,
Volumes of hyperbolic Haken manifolds, I, 3.1
Convention: T may be any simple graph and ρ any action by automorphisms, where the sources take a tree and an action without inversions; M is connected in the sources, and for other M only the component of the base point matters; transverse means that the map crosses the midpoints, as in `IsDualMap`. -/
def IsDualSurface (T : SimpleGraph V) (ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T))
    (S : Set M) : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
    _root_.Manifold3.IsTwoSided S ∧ ∃ F, IsDualMap T ρ S F

end Published.Manifold3
