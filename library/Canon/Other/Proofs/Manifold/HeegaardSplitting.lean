import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Analysis.Complex.Basic

/-!
# Handlebodies and Heegaard splittings

The standard handlebody of genus `g` is the product of a round disc with `g` round holes and a
closed interval. A Heegaard splitting divides a space into two such pieces along their common
boundary.
-/

namespace Canon

open Set Metric

/-- The planar region left when `g` open unit discs, centred at `3, 6, …, 3g`, are removed from
the closed disc of radius `3g + 2` about the origin. -/
def discWithHoles (g : ℕ) : Set ℂ :=
  closedBall (0 : ℂ) (3 * g + 2) \ ⋃ i : Fin g, ball (3 * ((i : ℂ) + 1)) 1

/-- The standard handlebody of genus `g`: a disc with `g` holes times the unit interval. -/
def standardHandlebody (g : ℕ) : Set (ℂ × ℝ) := discWithHoles g ×ˢ Icc 0 1

/-- A space is a handlebody of genus `g` when it is homeomorphic to the standard one.
-/
def IsHandlebody (g : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ standardHandlebody g)

/-- The closed subsets `U` and `V` form a Heegaard splitting of genus `g` of `M`: each is a
handlebody of genus `g`, together they cover `M`, and their intersection is exactly the boundary
of each. The intersection is the splitting surface.

-/
structure IsHeegaardSplitting {M : Type*} [TopologicalSpace M] (g : ℕ) (U V : Set M) : Prop where
  isClosed_left : IsClosed U
  isClosed_right : IsClosed V
  union_eq_univ : U ∪ V = univ
  isHandlebody_left : IsHandlebody g U
  isHandlebody_right : IsHandlebody g V
  inter_eq_boundary_left : Subtype.val '' manifoldBoundary 3 U = U ∩ V
  inter_eq_boundary_right : Subtype.val '' manifoldBoundary 3 V = U ∩ V

end Canon
