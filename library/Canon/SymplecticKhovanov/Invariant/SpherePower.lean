import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Products of two-spheres in a normed space

The Lagrangians of crossingless matchings of `n` arcs are diffeomorphic to `(S²)ⁿ`.

## Main definitions

* `SymplecticKhovanov.IsSpherePower n L`: the set `L` is diffeomorphic to `(S²)ⁿ`.
-/

open Set Metric
open scoped ContDiff

namespace SymplecticKhovanov

/-- The subset `L` of a normed space is diffeomorphic to the product of `n` two-spheres: smooth
maps in the two directions restrict to mutually inverse bijections of `(S²)ⁿ ⊆ (ℝ³)ⁿ` and `L`.
For a compact submanifold `L` this says that `L` is diffeomorphic to the manifold `(S²)ⁿ`, by
`Checks.SpherePower.isSpherePower_range_iff`.

See more: seidel-smith-link-invariant-symplectic p.38
See more: seidel-smith-link-invariant-symplectic p.4
Convention: S² is the unit sphere of ℝ³; a map of subsets is smooth when a smooth map of the whole spaces restricts to it, which for compact submanifolds is the usual smoothness. -/
def IsSpherePower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (L : Set E) : Prop :=
  ∃ (f : (Fin n → EuclideanSpace ℝ (Fin 3)) → E) (g : E → Fin n → EuclideanSpace ℝ (Fin 3)),
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      BijOn f (univ.pi fun _ => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) L ∧
      InvOn g f (univ.pi fun _ => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) L

end SymplecticKhovanov
