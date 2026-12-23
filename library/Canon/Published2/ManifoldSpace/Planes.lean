import Canon.Published2.ManifoldSpace.Space

/-!
# Affine planes with constant structure

In the space of the submanifolds of `V` with a `ξ`-structure lie the affine planes that are parallel
to a value `ξ y` and carry the constant structure `y`. Together with the empty manifold, to which a
plane converges when it moves off to infinity, they form a copy of the Thom space of the bundle of
complements of the planes `ξ y`. The inclusion of this subspace is the last step from the cobordism
category to the Madsen–Tillmann spectrum.

## Main definitions

* `Published2.ManifoldSpace.affinePlane ξ y v`: the plane through `v` parallel to `ξ y`.
* `Published2.ManifoldSpace.affinePlanes ξ`: the set of these planes and the empty manifold.
-/

namespace Published2.ManifoldSpace

variable {V Y : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **affine plane** through the point `v` that is parallel to the subspace `ξ y`, with the
constant structure `y`: the manifold with structure that belongs to the point `(y, v)` of the Thom
space of the complements of the planes `ξ y`.

See more: schommer-pries-invertible-tft p.25
See more: standard textbooks
Convention: a manifold with its structure is the graph of the structure; the point of the quotient `V / ξ y` is given by any vector `v` that represents it. -/
def affinePlane (ξ : Y → Submodule ℝ V) (y : Y) (v : V) : Set (V × Y) :=
  {z | z.1 - v ∈ ξ y ∧ z.2 = y}

/-- The set of the **affine planes** with constant structure, together with the empty manifold: the
image of the Thom space of the complements of the planes `ξ y` in the space of submanifolds of `V`
with a `ξ`-structure.

See more: schommer-pries-invertible-tft p.25
See more: bokstedt-madsen-cobordism-category-waldhausen p.10
Convention: a set of graphs of structures; the families with members in it form the subspace of affine planes. -/
def affinePlanes (ξ : Y → Submodule ℝ V) : Set (Set (V × Y)) :=
  insert ∅ (Set.range fun p : Y × V => affinePlane ξ p.1 p.2)

end Published2.ManifoldSpace
