/-
Framed links in 3-manifolds with torus ends.
-/
import Canon.Knot.Tube
import Canon.Published3.Manifold3.TorusEnds

/-!
# Framed links in 3-manifolds with torus ends

A framed link in an oriented 3-manifold with torus ends is given by a tubular neighbourhood of the
link, a solid torus around each component.

## Main definition

* `Published3.TorusEndedManifold.FramedLink M n`: framed links with `n` components in `M`.
-/

namespace Published3.TorusEndedManifold

open scoped Manifold

universe u v

/-- A framed link with `n` components in the 3-manifold `M` with torus ends: a link together with
a tubular neighbourhood.  The tubular neighbourhood consists of disjoint solid tori around the
components, and its parametrisation frames the link by the parallel `t ↦ tube i (t, 1)` of each
component.

See more: standard textbooks
Convention: smooth links with any number of components, in any oriented 3-manifold with torus ends; each solid torus comes with a collar, as the image of `S¹ × ℂ`, and may reverse the orientation. -/
structure FramedLink {ι : Type v} (M : TorusEndedManifold.{u} ι) (n : ℕ) where
  /-- The link. -/
  link : Knot.Link (𝓡 3) M.carrier n
  /-- The solid tori around its components. -/
  tube : Knot.Tube link

end Published3.TorusEndedManifold
