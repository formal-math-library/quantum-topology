/-
Cusped hyperbolic 3-manifolds.
-/
import Canon.Hyperbolic.SimplexSign

/-!
# Cusped hyperbolic 3-manifolds

The 3D index is an invariant of cusped hyperbolic 3-manifolds: oriented complete hyperbolic
3-manifolds that have finite volume and are not compact, such as the complement of the figure-eight
knot.  Outside a compact part such a manifold consists of cusps, each of them the product of a torus
and a half-line.

## Main definition

* `Hyperbolic.CompleteStructure.IsCuspedManifold S`: the complete hyperbolic structure `S` is that
  of a cusped hyperbolic 3-manifold.
-/

namespace Hyperbolic.CompleteStructure

/-- The space `X` with the complete hyperbolic structure `S` is a **cusped hyperbolic 3-manifold**:
it is oriented, its volume is finite, and it is not compact.  It is connected, being an orbit space
of hyperbolic 3-space.

See more: baseilhac-benedetti-classical-quantum-dilogarithmic p.4 ; ghrs-1-efficient-triangulations p.4
Convention: the orientation is the one that comes from the standard orientation of hyperbolic space; the opposite one belongs to the mirror image of the structure. -/
structure IsCuspedManifold {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) : Prop where
  /-- The manifold is oriented. -/
  isOriented : S.IsOriented
  /-- The volume of the manifold is finite. -/
  volume_lt_top : S.volume < ⊤
  /-- The manifold is not compact. -/
  not_compactSpace : ¬ CompactSpace X

end Hyperbolic.CompleteStructure
