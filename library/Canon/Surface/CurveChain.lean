/-
Chains of curves on a surface.
-/
import Canon.Surface.CrossOnce
import Canon.Surface.Curve
import Mathlib.Logic.Function.Basic

/-!
# Chains of curves

## Main definition

* `Surface.IsCurveChain c`: consecutive curves cross once and the others are disjoint.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The subsets `c 0`, …, `c (n - 1)` form a *chain*: they are simple closed curves, each
crosses the next transversally in exactly one point, and any two that are not next to each other
are disjoint.

See more: standard textbooks -/
structure IsCurveChain (c : Fin n → Set X) : Prop where
  /-- Every member is a simple closed curve. -/
  isSimpleClosedCurve : ∀ i, IsSimpleClosedCurve (c i)
  /-- Neighbours cross once. -/
  crossOnce : ∀ i j : Fin n, (j : ℕ) = i + 1 → CrossOnce (c i) (c j)
  /-- The others are disjoint. -/
  disjoint : ∀ i j : Fin n, (i : ℕ) + 2 ≤ j → Disjoint (c i) (c j)

end Surface
