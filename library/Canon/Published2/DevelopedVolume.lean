/-
The volume of a hyperbolic structure that need not be complete.
-/
import Canon.Hyperbolic.DevelopingPair

/-!
# The volume of a hyperbolic structure

A hyperbolic structure on a 3-manifold, complete or not, has a volume. It is computed in the
universal cover, which the developing map sends to hyperbolic space.

## Main definition

* `Published2.DevelopedVolume.developedVolume P`: the volume of the hyperbolic structure `P`.
-/

open Hyperbolic
open scoped ENNReal MeasureTheory

namespace Published2.DevelopedVolume

/-- The **volume** of a 3-manifold for the hyperbolic structure with the developing pair `P`, which
need not be complete. A measurable set `B` of points of the universal cover, no two of them over one
point of the manifold, has as its volume the integral over hyperbolic space of the number of the
points of `B` that develop to a point. The volume of the manifold is the supremum of these volumes.

See more: costantino-6j-hyperbolic-volume p.14 ; purcell-hyperbolic-knot-theory p.106
Convention: the supremum replaces the choice of a fundamental set; each set with exactly one point over every point of the manifold attains it. -/
noncomputable def developedVolume {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [Group Γ] [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e) :
    ℝ≥0∞ :=
  ⨆ B ∈ {B : Set E | MeasurableSet[borel E] B ∧ ∀ γ : Γ, γ ≠ 1 → Disjoint ((γ • ·) '' B) B},
    ∫⁻ x, (B ∩ P.dev ⁻¹' {x}).encard

end Published2.DevelopedVolume
