/-
The Poisson bracket of Mondello in lambda lengths, and smooth functions on decorated Teichmüller
space.
-/
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Teichmuller.Decorated
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Functions and brackets in lambda lengths

Two ends of edges at one puncture of an ideal triangulation cut the horocycle there into two arcs,
whose lengths are sums of the horocyclic segments in the corners between them.  In lambda lengths
`y` the segment in a corner with adjacent sides `a`, `b` and opposite side `c` has length
`y c / (y a * y b)`.  The bivector of Mondello is a sum over the ordered pairs of ends at a
puncture: each contributes the wedge of the derivatives along the lengths of the two edges, times
the difference of the two arcs divided by the length of the horocycle.

## Main definitions

* `Teichmuller.cornerSucc T`: the next corner counterclockwise at the same puncture.
* `Teichmuller.cornerLength`, `Teichmuller.generalizedAngle`: horocyclic segments.
* `Teichmuller.lengthDerivative y e f`: the derivative along the length of the edge `e`.
* `Teichmuller.mondelloBracket T y f g`: the bracket of two functions of the lambda lengths.
* `Teichmuller.DecoratedSpace.IsSmooth f`: smooth functions on decorated Teichmüller space.
-/

open scoped ContDiff

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : Surface.IdealTriangulation S F E)

open Classical in
/-- The corner that follows the corner `p` counterclockwise around their common vertex: it lies
across the side that ends at the vertex of `p`.  A corner at an unglued side is sent to itself. -/
def cornerSucc (p : F × Fin 3) : F × Fin 3 :=
  if h : ∃ q, Surface.CornerGlued T.side q p then h.choose else p

/-- The length of the horocyclic segment in the corner `p` at the lambda lengths `y`: the side
opposite to the vertex over the product of the two sides at the vertex. -/
def cornerLength (y : E → ℝ) (p : F × Fin 3) : ℝ :=
  y (T.side p.1 (p.2 + 1)) / (y (T.side p.1 p.2) * y (T.side p.1 (p.2 + 2)))

open Classical in
/-- The generalized angle from the end of an edge at the corner `p` to the end at the corner `q`,
an end being the start of the side of a corner: the horocyclic segment from the first to the
second in the positive direction.  It is `0` when the ends are equal or at different vertices. -/
def generalizedAngle (y : E → ℝ) (p q : F × Fin 3) : ℝ :=
  if h : ∃ m, (cornerSucc T)^[m] p = q then
    ∑ i ∈ Finset.range (Nat.find h), cornerLength T y ((cornerSucc T)^[i] p)
  else 0

variable [Fintype F] [Fintype E] [DecidableEq E]

/-- The derivative `∂f/∂l(e)` at `y` along the length `l(e) = 2 * log (y e)` of the edge `e`. -/
def lengthDerivative (y : E → ℝ) (e : E) (f : (E → ℝ) → ℂ) : ℂ :=
  (y e / 2) • fderiv ℝ f y (Pi.single e 1)

/-- **Mondello's Weil–Petersson Poisson bracket** of two functions `f`, `g` of the lambda lengths
of an ideal triangulation, at the point `y`.  It is the bivector
`1/4 ∑ (θ' - θ)/r ∂/∂l(α) ∧ ∂/∂l(β)` with `l = 2 log y`, the sum being over the ordered pairs of
ends of edges `α`, `β` at a puncture of horocycle length `r`, where `θ` is the positive
horocyclic segment from the end of `α` to that of `β` and `θ'` the one back, so `θ + θ' = r`.

See more: roger-yang-skein-algebra-arcs p.15 ; roger-yang-skein-algebra-arcs p.26
Convention: `(X ∧ Y)(f, g) = (Xf * Yg - Xg * Yf) / 2`, with which the printed double sum, where two ends of different edges occur in both orders, has the value `1/16` of p.26; sides are listed counterclockwise; meant for positive `y` and surfaces without boundary; pairs of ends at different vertices count `0`. -/
def mondelloBracket (y : E → ℝ) (f g : (E → ℝ) → ℂ) : ℂ :=
  1 / 4 * ∑ p : F × Fin 3, ∑ q : F × Fin 3,
    (((generalizedAngle T y q p - generalizedAngle T y p q) /
        (generalizedAngle T y p q + generalizedAngle T y q p) : ℝ) : ℂ) *
      ((lengthDerivative y (T.side p.1 p.2) f * lengthDerivative y (T.side q.1 q.2) g -
        lengthDerivative y (T.side p.1 p.2) g * lengthDerivative y (T.side q.1 q.2) f) / 2)

namespace DecoratedSpace

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The smooth functions on the decorated Teichmüller space: in the lambda lengths
`exp (δ / 2)` of every ideal triangulation they are smooth functions on the positive orthant.

See more: roger-yang-skein-algebra-arcs p.15
Convention: the smooth structure is the one for which lambda lengths are coordinates, as on p.15; functions are complex valued; every function qualifies when there is no ideal triangulation. -/
def IsSmooth (f : DecoratedSpace ι → ℂ) : Prop :=
  ∀ (F E : Type) [Fintype E] (T : Surface.IdealTriangulation S F E),
    ∃ G : (E → ℝ) → ℂ, ContDiffOn ℝ ∞ G {y | ∀ e, 0 < y e} ∧
      ∀ x, f x = G fun e => Real.exp (signedLength x (T.edgeSet e) / 2)

end DecoratedSpace

end Teichmuller
