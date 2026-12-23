/-
Hyperbolic structures whose metric completion is a complete hyperbolic manifold.
-/
import Canon.Hyperbolic.Completion

/-!
# Completion to a hyperbolic manifold

The metric completion of an incomplete hyperbolic 3-manifold need not be a manifold. In hyperbolic
Dehn surgery it is one: the completion adds a closed geodesic at each end that is filled, and the
hyperbolic structure extends over it.

## Main definition

* `Published2.HyperbolicDeformation.IsCompletedBy P Z`: the completion of the hyperbolic structure
  `P` is a complete hyperbolic structure on `Z`.
-/

open Hyperbolic

namespace Published2.HyperbolicDeformation

variable {X : Type*} [TopologicalSpace X]

/-- The hyperbolic structure `P` on the 3-manifold `X` is **completed by** `Z`: the metric
completion of `X` is a hyperbolic manifold homeomorphic to `Z`. That is, the space `Z` has a
complete hyperbolic structure `S'`, and it is the metric completion of `X` through a map `f` that is
in the universal covers the developing map of `P`, so that the structure `S'` extends the structure
`P`.

See more: thurston-gt3m-notes p.68 ; purcell-hyperbolic-knot-theory p.121
Convention: `Z` has no boundary; when `X` is filled at some of its ends only, it is the interior of the filled manifold. -/
def IsCompletedBy {E Γ : Type*} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e) (Z : Type*)
    [TopologicalSpace Z] : Prop :=
  ∃ (S' : CompleteStructure Z) (f : X → Z),
    (∀ p : E, f (e.symm (Quotient.mk _ p)) = S'.proj (P.dev p)) ∧
    IsMetricCompletion P.hyperbolicEDist S'.developingPair.hyperbolicEDist f

end Published2.HyperbolicDeformation
