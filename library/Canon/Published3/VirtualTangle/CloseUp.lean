/-
Closing the ends of a virtual tangle diagram along a pairing.
-/
import Canon.Published3.VirtualTangle.Wire

/-!
# Closures of virtual tangle diagrams

The ends of a virtual tangle diagram can be joined outside it, in any pairs, by arcs without real
crossings.  The result is a closed diagram.  The numerator and the denominator of a diagram with
four ends are closures of this kind.

## Main definitions

* `Published3.VirtualTangleDiagram.outerArcs`: a pairing of the ends, as a wiring diagram.
* `Published3.VirtualTangleDiagram.closeUp`: the diagram with its ends joined in pairs.
-/

namespace Published3.VirtualTangleDiagram

open BarNatan

variable {k : ℕ}

/-- The wiring diagram of the arcs outside a diagram with `k` ends that join the end `q` to the end
`b q`: it has one input with `k` points, and an output without points. -/
def outerArcs (b : Fin k → Fin k) (hb : ∀ q, b (b q) = q) (hb' : ∀ q, b q ≠ q) :
    ArcDiagram (Fin 1) (fun _ => k) 0 where
  pair := Sum.map id fun y => ⟨y.1, b y.2⟩
  pair_pair := by
    rintro (q | ⟨i, q⟩)
    · exact q.elim0
    · exact congrArg (fun q => (Sum.inr ⟨i, q⟩ : ArcEnd (Fin 1) (fun _ => k) 0)) (hb q)
  pair_ne := by
    rintro (q | ⟨i, q⟩) h
    · exact q.elim0
    · exact hb' q (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
  loops := 0

/-- The **closure** of a virtual tangle diagram along a pairing of its ends: the closed diagram
obtained by joining every end `q` to the end `b q` by an arc outside the diagram.  These arcs meet
each other, if at all, in virtual crossings.  An arc whose two ends are joined to each other becomes
a closed curve without crossings.

See more: purcell-hyperbolic-knot-theory p.209
See more: bar-natan-dancso-w-knotted-ii p.12
Convention: wider than the first source, whose numerator joins the ends of a rational tangle in one way: here any virtual diagram and any pairing of its ends, given by the map that sends each end to its partner; the second source's operation for the wiring diagram made of these arcs. -/
def closeUp (b : Fin k → Fin k) (hb : ∀ q, b (b q) = q) (hb' : ∀ q, b q ≠ q)
    (D : VirtualTangleDiagram k) : VirtualTangleDiagram 0 :=
  wire (outerArcs b hb hb') fun _ => D

end Published3.VirtualTangleDiagram
