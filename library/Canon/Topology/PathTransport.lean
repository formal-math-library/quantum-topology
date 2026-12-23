/-
Path transports: the representations of the fundamental groupoid of a space in a group.
-/
import Mathlib.Topology.Homotopy.Path

/-!
# Path transports

A *path transport* on a space `X` with values in a group `G` assigns an element of `G` to every
path of `X`, the product to a concatenation and the same element to homotopic paths.  It is a
representation of the fundamental groupoid of `X` in `G`: a functor from the fundamental
groupoid to the group, taken as a groupoid with one object.

Path transports describe the principal bundles with a discrete structure group `G`, the regular
coverings with group `G`.  When a point is chosen in every fibre of such a bundle, the lift of
a path which starts at the chosen point over the source ends at a translate of the chosen point
over the target, and the group element of the translate is the transport of the path.  Another
choice of the points changes the transport of a path from `x` to `y` to `(h x)⁻¹ * g * h y`,
for a function `h` from `X` to `G`.

## Main definition

* `PathTransport X G`: the path transports on `X` with values in `G`.
-/

universe u v

/-- A **path transport** on the space `X` with values in the group `G`: a flat connection on a
trivialised principal `G`-bundle over `X`, given as a functor from the paths of `X` to the
group `G`, a category with one object.  It assigns an element of `G` to every path of `X`, the
product of the elements to a concatenation of two paths, in the order in which the paths are
run through, and, being flat, the same element to two paths that are homotopic with fixed end
points; so it is a representation of the fundamental groupoid of `X` in `G`.  The parallel
transport of a principal bundle over `X` with a discrete structure group `G`, for which a point
is chosen in every fibre, is a path transport.

See more: bartlett-thesis-categorical-aspects-tqft p.64
Convention: flatness is part of the structure; the transport is covariant, the transport of `γ` followed by `γ'` being the product of the transport of `γ` and the transport of `γ'`; paths are continuous, and the trivialisation is a choice of a point in every fibre, which need not be continuous. -/
structure PathTransport (X : Type u) [TopologicalSpace X] (G : Type v) [Group G] where
  /-- The group element of a path. -/
  toFun : ∀ {x y : X}, Path x y → G
  /-- Concatenation of paths goes to the product. -/
  map_trans : ∀ {x y z : X} (γ : Path x y) (γ' : Path y z),
    toFun (γ.trans γ') = toFun γ * toFun γ'
  /-- Homotopic paths have the same group element. -/
  map_homotopic : ∀ {x y : X} {γ γ' : Path x y}, γ.Homotopic γ' → toFun γ = toFun γ'
