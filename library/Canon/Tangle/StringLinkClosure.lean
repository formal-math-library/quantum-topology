/-
The closure of a string link.
-/
import Canon.Tangle.StringLink
import Canon.Tangle.Isotopy
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The closure of a string link

A string link is closed to a link of `ℝ³` by joining the lower end of every strand to its upper
end by an arc in the plane `y = 0`, outside the box, these arcs being disjoint.

## Main definition

* `TangleB.ClosesTo T L`: the link `L` is a closure of the string link `T`, up to isotopy.
-/

open Set
open scoped Manifold

namespace TangleB

/-- The point of Euclidean 3-space with the coordinates of a point of a box. -/
def toSpace (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, q.2.1, q.2.2]

/-- `T.ClosesTo L` says that the link `L` of `ℝ³` is a closure of the string link `T`: after a
fixed-end isotopy of `T` to a tangle `T'` whose `i`-th strand starts where the `i`-th strand
of `T` does, so that the strands keep their numbering, there is a link `K`, isotopic to `L`
with the same numbering and orientations of the components, whose `i`-th component runs along the `i`-th
strand of `T'`, in the direction of the strand, and returns from the lower end of this strand to
the upper one through points of the plane `y = 0` that lie outside the box.

The returning arcs are disjoint, as `K` is a link, so they are nested and have no crossings in the
plane of projection. Two closures of a string link are isotopic: `TangleB.ClosesTo.isotopicB`.

See more: nosaka-milnor-orr-invariants p.3
See more: standard textbooks
See more: bgrt-aarhus-integral-rational p.62
Convention: the returning arcs of the sources lie in the plane `y = 0` outside the box; no framing and no marked points are carried; the isotopy of the tangle lets them meet the strands smoothly; strands run downwards here, upwards in the source, which reverses all components at once; only string links close. -/
def ClosesTo {n : ℕ} (T : TangleB n 0)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  (∃ p : Fin n → ℝ, T.IsStringLink p) ∧
    ∃ (T' : TangleB n 0) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      T.FixedEndIsotopic T' ∧ (∀ i, T'.arc i 0 = T.arc i 0) ∧ L.IsotopicB K ∧
        ∀ i, ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
          f 1 < f 0 + 2 * Real.pi ∧
          (∀ s ∈ Icc (0 : ℝ) 1, K i (f s) = toSpace (T'.arc i s)) ∧
          ∀ t ∈ Ioo (f 1) (f 0 + 2 * Real.pi),
            K i t 1 = 0 ∧ ¬(K i t 0 ∈ Icc 0 T'.width ∧ K i t 2 ∈ Icc 0 T'.height)

end TangleB
