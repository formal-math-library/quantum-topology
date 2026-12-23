/-
Ricci flows written in coordinates.
-/
import Canon.Riemannian.Ricci

/-!
# Ricci flows in coordinates

In a chart a family of Riemannian metrics becomes a function of the time and of the point of `ℝⁿ`,
whose values are bilinear forms.

* `Published3.RicciFlow.IsMetricFamilyOn g I U`: the family `g` is a smooth family of Riemannian
  metrics on the open set `U`, for the times in the interval `I`.
* `Published3.RicciFlow.IsCoordinateFlowOn g I U`: in addition it solves the equation
  `∂g/∂t = -2 Ric(g)` of the Ricci flow.
-/

open scoped ContDiff

namespace Published3.RicciFlow

variable {n : ℕ}

/-- The family `g` is a **smooth family of Riemannian metrics** in coordinates, on the set `U` of
positions in `ℝⁿ` and for the times in `I`: here `I` is an interval with more than one point, `U` is
open, `g_t(y)` is smooth in the time and the position together, and for `t` in `I` and `y` in `U` it
is a symmetric and positive definite bilinear form.

See more: standard notion (smooth one-parameter family of Riemannian metrics)
Convention: the interval may contain its ends, where smoothness is that of Mathlib's ContDiffOn; values of the family at other times and positions do not matter. -/
structure IsMetricFamilyOn
    (g : ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  /-- The times form an interval. -/
  ordConnected : I.OrdConnected
  /-- The interval has more than one point. -/
  nontrivial : I.Nontrivial
  /-- The positions form an open set. -/
  isOpen : IsOpen U
  /-- The coefficients are smooth in the time and the position together. -/
  contDiffOn : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => g p.1 p.2) (I ×ˢ U)
  /-- The bilinear forms are symmetric. -/
  symm : ∀ t ∈ I, ∀ y ∈ U, ∀ v w, g t y v w = g t y w v
  /-- The bilinear forms are positive definite. -/
  pos : ∀ t ∈ I, ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < g t y v v

/-- The family `g` is a **Ricci flow in coordinates**, on the open set `U` of positions in `ℝⁿ` and
for the times in the interval `I`: it is a smooth family of Riemannian metrics with
`∂g/∂t = -2 Ric(g)`.

Original citation: Hamilton, Three-manifolds with positive Ricci curvature.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 3.1 (after Hamilton, 1982); Cao, Zhu, Hamilton-Perelman's Proof of the Poincaré
Conjecture and the Geometrization Conjecture, arXiv:math/0612069, Chapter 1; Freed, Differential
geometry (lecture notes), Remark 25.14: the Ricci flow equation)
Convention: the Ricci tensor is that of `Riemannian.ricci`, positive on round spheres; at an end of the interval that belongs to it the derivative in time is one-sided. -/
structure IsCoordinateFlowOn
    (g : ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop extends IsMetricFamilyOn g I U where
  /-- The evolution equation; the derivative in time exists because the family is smooth. -/
  derivWithin_eq : ∀ t ∈ I, ∀ y ∈ U, ∀ v w,
    derivWithin (fun s => g s y v w) I t = -2 * Riemannian.ricci (g t) y v w

end Published3.RicciFlow
