/-
The vector potential of a magnetic monopole in Euclidean 3-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The vector potential of a magnetic monopole

The field of a magnetic monopole of unit strength at the origin of `ℝ³` is `B(x) = x / |x|³`.  Its
flux through every sphere around the origin is `4π`, so that it has no vector potential on all of
`ℝ³ ∖ {0}`.  It has one outside any half-line that ends at the origin, the string of Dirac.

## Main definition

* `Published3.monopolePotential a x`: the potential at `x` whose string is the half-line in the
  direction opposite to `a`.
-/

open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Published3

/-- **The vector potential of a magnetic monopole** of unit strength at the origin of `ℝ³`, whose
string is the half-line `{-s a | s ≥ 0}`, for a vector `a ≠ 0`:
`A(x) = (a × x) / (|x| (|a| |x| + a · x))`.  In polar coordinates around the axis `a`, with `θ` the
angle between `a` and `x`, this is the field of length `tan (θ / 2) / |x|` that points along the
circles of latitude, in the sense in which `a` sees them run counterclockwise.  Away from the string
its curl is the field `x / |x|³` of the monopole.

Original citation: Dirac, Quantised singularities in the electromagnetic field.
See more: Heras, Dirac quantisation condition: a comprehensive review, arXiv:1810.13403, §3, eq. (13)
(after Dirac, 1931)
Convention: the monopole has unit strength, with the field `x / |x|³` of flux `4π`; the string points away from `a`, whose length does not matter; on the string and at the origin, where the potential is not defined, the value is `0`, and for `a = 0` it is `0` everywhere. -/
def monopolePotential (a x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖x‖ * (‖a‖ * ‖x‖ + ⟪a, x⟫))⁻¹ • WithLp.toLp 2 (⇑a ⨯₃ ⇑x)

end Published3
