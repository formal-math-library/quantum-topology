/-
The framed tangle of a Kirby tangle whose dots are erased.
-/
import Canon.Lemmas.StatementNotions.SpanningDisks

/-!
# Erasing the dots

A dotted unknot of a Kirby tangle stands for a 1-handle.  Without its dot it is an undotted unknot
of framing `0`, which stands for a trivially attached 2-handle; this keeps the front boundary.

## Main definitions

* `StatementNotions.KirbyTangle.eraseDots`: the framed tangle in which the dots are erased.
-/

open Metric Set TangleB
open scoped Real ContDiff

noncomputable section

namespace StatementNotions

variable {a c m : ℕ}

/-- The framed tangle `T` together with the boundary circles of the disks `Δ i`, which are framed by
vectors tangent to the disks and so have framing `0`. -/
def withBoundaries (T : FramedTangleB a c) {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    (h : AreSpanningDisks T.toTangleB Δ) : FramedTangleB a (c + m) where
  __ := T
  circle := Fin.append T.circle fun i t => Δ i (circleMap 0 1 (2 * π * t))
  circleFrame := Fin.append T.circleFrame fun i t =>
    fderiv ℝ (Δ i) (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t))
  circle_contDiff := forall_append (ContDiff ℝ ∞) T.circle_contDiff h.contDiff_boundary
  circle_periodic := forall_append (Function.Periodic · 1) T.circle_periodic h.periodic_boundary
  circle_deriv_ne_zero := forall_append (fun f => ∀ t, deriv f t ≠ 0) T.circle_deriv_ne_zero
    h.deriv_boundary_ne_zero
  circle_injective := h.circle_injective
  arc_ne_circle i j t ht := forall_append (fun f => ∀ t', T.arc i t ≠ f t')
    (fun j => T.arc_ne_circle i j t ht) (h.arc_ne i ht) j
  circle_mem_openBox := forall_append (fun f => ∀ t, f t ∈ openBox T.width T.height)
    T.circle_mem_openBox h.boundary_mem_openBox
  circleFrame_not_tangent := forall_append₂ (fun f g => ∀ t r : ℝ, f t ≠ r • deriv g t)
    T.circleFrame_not_tangent h.boundary_not_tangent
  circleFrame_periodic := forall_append (Function.Periodic · 1) T.circleFrame_periodic
    h.periodic_boundaryFrame
  circleFrame_contDiff := forall_append (ContDiff ℝ ∞) T.circleFrame_contDiff
    h.contDiff_boundaryFrame

/-- The Kirby tangle `K` with the dots **erased**: the framed tangle made of the undotted tangle of
`K` and of its dotted unknots, which become undotted components of framing `0`.

See more: bbrp-algebraic-presentation-4 p.41
Convention: the framing along the spanning disk is the framing `0` of the trivially attached 2-handle that replaces a 1-handle. -/
def KirbyTangle.eraseDots (K : KirbyTangle a c m) : FramedTangleB a (c + m) :=
  withBoundaries K.toFramedTangleB K.areSpanningDisks

end StatementNotions

end
