/-
The self-intersection number of an immersed surface in an oriented 4-manifold.
-/
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The self-intersection number

For a generic immersion `f` of an oriented surface in an oriented 4-manifold `M` each double
point gets a sign, which does not depend on the order of the two sheets.  The self-intersection
number `μ(f)` is the sum of these signs.  When `M` is simply connected this is Wall's
self-intersection number, whose values lie in `ℤ`; in general it is its image under the
augmentation.

## Main definitions

* `TopologicalFour.selfIntersectionNumber oA oM f`: the sum of the signs of the double points.
-/

open scoped Manifold

noncomputable section

namespace TopologicalFour

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M]

/-- The **self-intersection number** `μ(f)` of a map `f` of an oriented surface `A` to an oriented
4-manifold `M`: the sum of the signs of its double points, each double point counted once.  It is
written as half the sum over the ordered pairs of different points with the same image, as the
two orders of a double point have the same sign.

See more: standard textbooks
Convention: Wall's number for simply connected `M`, in general its augmentation; meant for generic immersions of compact surfaces, where it is the finite sum over the double points; elsewhere non-transverse pairs count 0 and infinitely many nonzero signs give 0. -/
def selfIntersectionNumber (oA : Manifold.Orientation I A) (oM : Manifold.Orientation (𝓡∂ 4) M)
    (f : A → M) : ℤ :=
  (∑ᶠ p : {p : A × A // p.1 ≠ p.2}, Manifold.intersectionSign oA oA oM f f p.1.1 p.1.2) / 2

end TopologicalFour
