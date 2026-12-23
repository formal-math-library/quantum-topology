/-
Generic homotopies of systems of curves in a three-manifold.
-/
import Canon.Clasper.CurveSystem
import Canon.Knot.FiniteType

/-!
# Generic homotopies of curves

A homotopy between two links in a three-manifold can be put into general position. Then it consists of
embeddings except at finitely many times, when two strands pass through each other at one point. So every
homotopy of links is a sequence of isotopies and crossing changes.

## Main definition

* `Published2.FiniteType.IsGenericHomotopy I T F`: the smooth family `F` of systems of curves is in
  general position at the times in `T`.
-/

namespace Published2.FiniteType

open scoped Manifold ContDiff
open Clasper Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}

/-- The smooth family `F t` of systems of arcs and closed curves in the three-manifold `M` is a **generic
homotopy** during the interval of time `T`: all its members are immersions, and they are embeddings
except at finitely many times. At such a time just one pair of points of the curves has the same image,
and there the two strands pass through each other transversally: their two velocities and the velocity
with which the two points move relative to each other are linearly independent.

See more: standard textbooks
Convention: `T` is any set of times, `[0, 1]` for a homotopy between two links; the end points of `T` may be times of crossings, and the end points of the arcs may move; that `M` has dimension three is not part of the definition. -/
structure IsGenericHomotopy (I : ModelWithCorners ℝ E H) (T : Set ℝ) (F : ℝ → CurveParam a c → M) :
    Prop where
  /-- The arcs depend smoothly on the time and the parameter of the arc together. -/
  arc_contMDiff : ∀ i : Fin a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) I ∞
    fun p : ℝ × Icc (0 : ℝ) 1 => F p.1 (Sum.inl (i, p.2))
  /-- The closed curves depend smoothly on the time and the parameter of the curve together. -/
  circle_contMDiff : ∀ j : Fin c, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
    fun p : ℝ × ℝ => F p.1 (Sum.inr (j, p.2))
  /-- Parameters standing for the same point of a circle have the same image. -/
  apply_eq_of_sameParam : ∀ t x y, SameParam x y → F t x = F t y
  /-- The members are immersions. -/
  velocity_ne_zero : ∀ t ∈ T, ∀ x, velocity I (F t) x ≠ 0
  /-- The members are embeddings except at finitely many times. -/
  finite_crossings : {t ∈ T | ∃ x y, ¬ SameParam x y ∧ F t x = F t y}.Finite
  /-- At every time at most one pair of points of the curves has the same image. -/
  pair_unique : ∀ t ∈ T, ∀ x y x' y', ¬ SameParam x y → F t x = F t y → ¬ SameParam x' y' →
    F t x' = F t y' → (SameParam x x' ∧ SameParam y y') ∨ (SameParam x y' ∧ SameParam y x')
  /-- The two strands pass through each other transversally. -/
  linearIndependent : ∀ t ∈ T, ∀ x y, ¬ SameParam x y → F t x = F t y →
    LinearIndependent ℝ ![velocity I (F t) x, velocity I (F t) y,
      Knot.velocity I (fun s => F s x) t - Knot.velocity I (fun s => F s y) t]

end Published2.FiniteType
