import Mathlib.Analysis.Normed.Group.Basic

/-!
# Spun domains

Artin's spinning turns a figure of a half-space about the plane that bounds the half-space, and so
sweeps out a figure with one more dimension.  A domain that meets this plane in its boundary gives a
closed manifold.

## Main definition

* `Published2.spunDomain V f`: the domain `{f ≤ 0}` spun about its boundary.
-/

namespace Published2

/-- The *spun domain* of a function `f : X → ℝ`: the set of the zeros of `f p + ‖v‖ ^ 2` in `X × V`.
It arises from the domain of the points `p` with `f p ≤ 0` by spinning it about its boundary: over
an interior point `p` of the domain it consists of the vectors `v` of length `√(-f p)`, and these
spheres shrink to a point over the boundary, where `f` vanishes.

If `f` is a defining function of a compact domain of the plane and `V` is the plane too, the spheres
are circles and the spun domain is a closed 3-manifold in `ℝ⁴`.  It is the boundary of the product
of the domain with a disc, with rounded corners.

See more: standard notion (E. Artin, Zur Isotopie zweidimensionaler Flächen im R4) -/
def spunDomain {X : Type*} (V : Type*) [Norm V] (f : X → ℝ) : Set (X × V) :=
  {q | f q.1 + ‖q.2‖ ^ 2 = 0}

end Published2
