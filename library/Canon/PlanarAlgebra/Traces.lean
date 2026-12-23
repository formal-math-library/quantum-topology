/-
The traces of a planar algebra, after V. F. R. Jones, Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.RightTrace

/-!
# The traces of a planar algebra

An element of the level `P k` of a planar algebra is drawn as a box with `k` points on its top
edge and `k` points on its bottom edge.  Joining each point on the top edge to the point below
it by a string that passes on the left of the box gives a closed network, and the partition
function of this network is the left trace of the element; with the strings on the right of the
box one obtains the right trace.  On a spherical planar algebra the two agree, their common
value is the trace `Tr`, and dividing it by the `k`-th power of the loop parameter gives the
normalised trace `tr`.

## Main definitions

* `PlanarAlgebraB.Presentation.traces`: the four traces `tr_L`, `tr_R`, `Tr` and `tr` of an
  element of a level.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u} {K : Type w} {P : ℕ → Type v}

variable [Field K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The left trace of a presentation on `P k`: the partition function of the closed network
obtained from a combination of tangles presenting the element by closing all the strings around
the left.  The `i`-th end point on the top edge is joined to the `i`-th end point on the bottom
edge by a string that passes on the left of the tangle, the first string innermost; the outer
region of this network is shaded when `k` is odd. -/
noncomputable def Presentation.traces.left (Φ : Presentation K L P incl) (k : ℕ) (x : P k) : K :=
  Φ.partitionFunction (shade false k)
    (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (Function.surjInv (Φ.surjective k) x))

/-- The traces of an element `x` of the level `P k` of a planar algebra, in the order `tr_L`,
`tr_R`, `Tr`, `tr`.  The left trace `tr_L x` and the right trace `tr_R x` are the values of the
partition function on the closed networks obtained from `x` by joining each end point on the
top edge to the end point below it, by strings that pass on the left of `x`, respectively on
its right.  The trace `Tr x` is their common value on a spherical planar algebra, and the
normalised trace is `tr x = δ ^ (-k) * Tr x`, where `δ` is the loop parameter.

See more: jones-planar-algebras-i p.24
See more: jones-planar-algebras-i p.24
Convention: stated for every presentation: `Tr` is the right trace, `δ` the parameter of the loop with unshaded outer region (inverse zero if `δ = 0`), and the partition function is zero where a closed network presents no scalar; the values do not depend on the tangles chosen to present `x`. -/
noncomputable def Presentation.traces (Φ : Presentation K L P incl) (k : ℕ) (x : P k) :
    K × K × K × K :=
  (traces.left Φ k x, Φ.rightTrace k x, Φ.rightTrace k x,
    Φ.normalizedTrace k x)

end PlanarAlgebraB
