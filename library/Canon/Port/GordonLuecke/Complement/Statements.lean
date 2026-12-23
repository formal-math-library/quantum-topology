/-
Knots in the 3-sphere are determined by their complements: statement for a self-contained proof.
-/
import Canon.Knot.Tame
import Canon.Knot.Ambient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The knot complement theorem

A knot is a subset of the unit sphere of Euclidean 4-space, and its complement carries the
subspace topology.  If two tame knots have homeomorphic complements, then a homeomorphism of the
sphere carries one onto the other.
-/

open Metric

namespace Knot

/-- The knot complement theorem of Gordon and Luecke.  If the complements of two tame knots `K₁`
and `K₂` of the 3-sphere are homeomorphic as topological spaces, then `K₁` and `K₂` are coarsely
equivalent: a homeomorphism of the 3-sphere, not required to preserve the orientation, maps `K₁`
onto `K₂`.

Catalogue: qt-thm-w-port-gordon-luecke-knot-complement-theorem -/
theorem coarseEquivalent_of_nonempty_homeomorph_compl
    (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h₁ : IsTame K₁) (h₂ : IsTame K₂) (h : Nonempty (↥K₁ᶜ ≃ₜ ↥K₂ᶜ)) :
    CoarseEquivalent K₁ K₂ :=
  sorry

end Knot
