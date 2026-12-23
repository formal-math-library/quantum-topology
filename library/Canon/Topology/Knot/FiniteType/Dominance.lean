import Canon.Topology.Knot.FiniteType.Vassiliev
import Mathlib.LinearAlgebra.Span.Defs

namespace KnotType

/-- A complete class `U` of `F`-valued knot invariants: for every finite set `X` of knots, the
restrictions to `X` of the invariants in `U` span the `F`-module of all functions `X → F`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §3.2.4, unnumbered.
Catalogue: qt-def-complete-class-of-knot-invariants. -/
def IsCompleteInvariantClass (F : Type*) [Semiring F] (U : Set (KnotType → F)) : Prop :=
  ∀ X : Finset KnotType, Submodule.span F ((fun f (x : X) => f x) '' U) = ⊤

/-- The class `U` detects the unknot: every knot `K ≠ unknot` has `f K ≠ f unknot` for some
`f ∈ U`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §3.2.4, unnumbered.
Catalogue: qt-def-unknot-detection. -/
def DetectsUnknot {S : Type*} (U : Set (KnotType → S)) : Prop :=
  ∀ K : KnotType, K ≠ unknot → ∃ f ∈ U, f K ≠ f unknot

end KnotType
