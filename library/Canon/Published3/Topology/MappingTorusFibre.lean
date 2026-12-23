import Canon.Topology.MappingTorus

/-!
# Fibres of 3-manifolds that fibre over the circle

A surface in a 3-manifold is a fibre when the manifold is the mapping torus of a homeomorphism of
the surface, and the surface is the slice at height zero.

## Main definitions

* `Published3.MappingTorus.IsFibre S`: the subset `S` of a space is a fibre.
-/

namespace Published3.MappingTorus

/-- The surface `S` in the 3-manifold `M` is a **fibre**: `M` is the mapping torus of a
homeomorphism `φ` of `S`, by a homeomorphism that takes the class of `(x, 0)` to the point `x` of
`S`.

See more: purcell-hyperbolic-knot-theory p.265
Convention: `M` can be any topological space and `S` any subset; `(x, 0)` is glued to `(φ x, 1)`. -/
def IsFibre {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  ∃ (φ : S ≃ₜ S) (e : MappingTorusB φ ≃ₜ M), ∀ x : S, e (MappingTorusB.mk φ (x, 0)) = x

end Published3.MappingTorus
