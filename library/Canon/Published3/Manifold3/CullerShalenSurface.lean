/-
Essential surfaces in the sense of Culler and Shalen, with essential spheres.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Submanifold
import Mathlib.Topology.Connected.Basic

/-!
# The surfaces of Culler and Shalen

The surfaces that Culler and Shalen find in a compact 3-manifold, from an action of its fundamental
group on a tree, may have several components, and some of these may be 2-spheres that bound no ball.
In an irreducible manifold there are no such spheres, and the surfaces are the essential systems of
`Manifold3.IsEssentialSystem`.

## Main definition

* `Published3.IsCullerShalenSurface S`: `S` is a nonempty surface of this kind.
-/

namespace Published3

/-- The subset `S` of the 3-manifold `M` is an **essential surface in the sense of Culler and
Shalen**, connected or not: it is not empty, it is compact, properly embedded and two-sided, and
every component of `S`

* is incompressible, that is, its fundamental group injects into that of `M`, and the component does
  not bound a 3-ball, which is a condition on the components that are 2-spheres;
* is not parallel into the boundary of `M`.

See more: Culler and Shalen, Knots with only two strict essential surfaces, arXiv:math/0404195; Garden
and Tillmann, An invitation to Culler-Shalen theory in arbitrary characteristic, arXiv:2411.06859
(after Culler and Shalen, 1983) ; przytycki-sikora p.33
Convention: a 2-sphere is incompressible when it bounds no 3-ball; the surface may have boundary, which then lies on the boundary of `M`; boundary-incompressibility is not asked. -/
def IsCullerShalenSurface {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧ Manifold3.IsTwoSided S ∧
    ∀ s ∈ S, Manifold3.IsPi1Injective (connectedComponentIn S s) ∧
      ¬ Manifold3.BoundsBall (connectedComponentIn S s) ∧
      ¬ Manifold3.IsBoundaryParallel (connectedComponentIn S s)

end Published3
