/-
Tests for loops in the smooth and in the piecewise-linear category.
-/
import Canon.Surface.Loop
import Canon.Surface.Loop.Witnesses.Square
import Canon.Lemmas.Surface.SquareCircle
import Canon.Surface.SmoothLoop.Sanity
import Canon.Surface.Curve.Sanity

/-!
# Tests for `Surface.IsLoop`

In the smooth category the loops are the images of the smooth embeddings of the circle; round
circles and the circles around the holes of the standard surface of any genus are loops, and the
boundary of a square, a teardrop and a figure eight are not.  In the piecewise-linear category
the boundary of a square is a loop and the round circle is not.  In both categories a loop is a
simple closed curve.
-/

namespace Surface.LoopSanity

open Topology Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]

/-- In either category a loop is a simple closed curve in the topological sense. -/
theorem isSimpleClosedCurve_of_isLoop {c : SmoothOrPL I S} {C : Set S} (h : IsLoop c C) :
    IsSimpleClosedCurve C := by
  rcases c with ⟨hS⟩ | ⟨hS⟩
  · have : IsManifold I ∞ S := hS.down
    exact SmoothLoopSanity.isSimpleClosedCurve_of_isSmoothLoop h
  · obtain ⟨γ, -, hγ, hC⟩ := h
    obtain ⟨e⟩ := SquareCircle.nonempty_homeomorph
    exact ⟨γ ∘ e, hγ.comp e.isEmbedding, by rw [e.surjective.range_comp, hC]⟩

/-- A loop is compact, in either category. -/
theorem isCompact_of_isLoop {c : SmoothOrPL I S} {C : Set S} (h : IsLoop c C) : IsCompact C :=
  CurveSanity.isCompact_of_isSimpleClosedCurve (isSimpleClosedCurve_of_isLoop h)

/-- A point is no loop, in either category. -/
theorem not_isLoop_singleton (c : SmoothOrPL I S) (x : S) : ¬ IsLoop c ({x} : Set S) :=
  fun h => CurveSanity.not_isSimpleClosedCurve_singleton x (isSimpleClosedCurve_of_isLoop h)

/-- The empty set is no loop, in either category. -/
theorem not_isLoop_empty (c : SmoothOrPL I S) : ¬ IsLoop c (∅ : Set S) :=
  fun h => CurveSanity.not_isSimpleClosedCurve_empty (isSimpleClosedCurve_of_isLoop h)

/-- On a smooth surface without boundary the loops of the smooth category are the images of the
smooth embeddings of the circle in the sense of Mathlib. -/
theorem isLoop_smooth_iff_exists_isSmoothEmbedding {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
    [T2Space N] (h : IsManifold 𝓘(ℝ, V) ∞ N) (C : Set N) :
    IsLoop (.inl ⟨h⟩) C ↔
      ∃ γ : Circle → N, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, V) ∞ γ ∧ range γ = C :=
  SmoothLoopSanity.isSmoothLoop_iff_exists_isSmoothEmbedding C

end General

/-! ### The smooth category -/

/-- The unit circle is a loop of the smooth plane. -/
theorem isLoop_smooth_unit_circle (h : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ) :
    IsLoop (.inl ⟨h⟩) (Metric.sphere (0 : ℂ) 1) :=
  SmoothLoopSanity.isSmoothLoop_unit_circle

/-- On the standard closed surface of genus `g`, in particular for `g > 1`, the circle around a
hole, a curve of a pants decomposition, is a loop. -/
theorem isLoop_smooth_standard_hole (g : ℕ) (i : Fin g)
    (h : IsManifold (𝓡 2) ∞ (standard g)) :
    IsLoop (.inl ⟨h⟩) (range (holeLoop g i)) :=
  SmoothLoopSanity.isSmoothLoop_standard_hole g i

/-- The boundary of a square is no loop of the smooth plane: it has corners. -/
theorem not_isLoop_smooth_square (h : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ) :
    ¬ IsLoop (.inl ⟨h⟩) {w : ℂ | max |w.re| |w.im| = 1} :=
  SmoothLoopSanity.not_isSmoothLoop_square

/-- A teardrop is no loop of the smooth plane, although it is a simple closed curve. -/
theorem not_isLoop_smooth_teardrop (h : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ) : ¬ IsLoop (.inl ⟨h⟩)
    {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = 1 - x ∧ w.im = (1 - x) * (2 + y)} :=
  SmoothLoopSanity.not_isSmoothLoop_teardrop

/-- A figure eight is no loop: a loop is simple. -/
theorem not_isLoop_smooth_figureEight (h : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ) : ¬ IsLoop (.inl ⟨h⟩)
    {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = y ∧ w.im = x * y} :=
  SmoothLoopSanity.not_isSmoothLoop_figureEight

/-! ### The piecewise-linear category -/

/-- The plane is a piecewise-linear surface and a smooth one, so each category can be chosen for
it. -/
theorem exists_smoothOrPL_complex :
    PL.IsPLManifold 𝓘(ℝ, ℂ) ℂ ∧ IsManifold 𝓘(ℝ, ℂ) ∞ ℂ :=
  ⟨LoopWitness.isPLManifold_complex, inferInstance⟩

/-- The boundary of a square is a loop of the piecewise-linear plane. -/
theorem isLoop_piecewiseLinear_square (h : PL.IsPLManifold 𝓘(ℝ, ℂ) ℂ) :
    IsLoop (.inr ⟨h⟩) {w : ℂ | max |w.re| |w.im| = 1} :=
  ⟨_, LoopWitness.isPLMap_squareMap, LoopWitness.isEmbedding_squareMap,
    LoopWitness.range_squareMap⟩

/-- The round circle is no loop of the piecewise-linear plane. -/
theorem not_isLoop_piecewiseLinear_unit_circle (h : PL.IsPLManifold 𝓘(ℝ, ℂ) ℂ) :
    ¬ IsLoop (.inr ⟨h⟩) (Metric.sphere (0 : ℂ) 1) := by
  rintro ⟨γ, hγ, he, hr⟩
  exact LoopWitness.not_range_subset_unitCircle hγ he.injective hr.subset

/-- A point is no loop of the piecewise-linear plane. -/
theorem not_isLoop_piecewiseLinear_singleton (h : PL.IsPLManifold 𝓘(ℝ, ℂ) ℂ) :
    ¬ IsLoop (.inr ⟨h⟩) ({0} : Set ℂ) :=
  not_isLoop_singleton _ _

end Surface.LoopSanity
