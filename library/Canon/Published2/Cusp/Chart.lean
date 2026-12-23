/-
Coordinate functions near the cusps of a quotient of the upper half-plane.
-/
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Charts at cusps

A discrete group `Γ` of Möbius transformations of the upper half-plane may have cusps.  If `∞` is
a cusp, then the elements of `Γ` that fix it are the translations by the multiples of a number `h`,
and these are the only elements that identify points with large imaginary parts.  So the function
`exp (2 π i z / h)` maps a neighbourhood of the cusp in the quotient onto a disc with its centre
removed.  If the cusp is added to the quotient, then it becomes the centre of the disc, and the
function is a coordinate near the cusp.

## Main definitions

* `Published2.Cusp.IsChart p x σ h`: the function `exp (2 π i σ⁻¹(z) / h)` is a coordinate near the
  cusp `σ ∞`, which `p` sends to `x`.
-/

namespace Published2.Cusp

open UpperHalfPlane Filter
open scoped MatrixGroups

/-- The function `exp (2 π i σ⁻¹(z) / h)` of `z` is a **coordinate near the cusp** `σ ∞`.  Here `p`
maps the upper half-plane to a surface `X`, the quotient by a Fuchsian group with its cusps added,
and the cusp is the point `x` of `X`.  In detail: the surface has a chart `e` at `x` with `e x = 0`,
and `e (p (σ z)) = exp (2 π i z / h)` for all `z` with a large imaginary part.  The positive number
`h` is the width of the cusp.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.37.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 7, §7.3
Convention: for any map `p` and any real matrix `σ` of determinant `1`; the chart is topological. -/
def IsChart {X : Type*} [TopologicalSpace X] (p : ℍ → X) (x : X) (σ : SL(2, ℝ)) (h : ℝ) : Prop :=
  0 < h ∧ ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧ e x = 0 ∧
    ∀ᶠ z in atImInfty, p (σ • z) ∈ e.source ∧ e (p (σ • z)) = Function.Periodic.qParam h z

end Published2.Cusp
