/-
Tests for taut curve diagrams.
-/
import Canon.Skein.Diagram.TautDiagram
import Canon.Skein.Diagram.Taut
import Canon.Lemmas.CurveDiagram.Homotopic
import Canon.Lemmas.CurveDiagram.PuncturedPlane

/-!
# Tests for `CurveDiagram.IsTautDiagram`

The first part gives the properties of taut diagrams on every marked surface: the notion agrees
with `CurveDiagram.IsTaut` of the library; a taut diagram has at most as many crossings as every
diagram homotopic to it, so that taut diagrams homotopic to each other have the same number of
crossings; a diagram without crossings and without trivial components is taut; the empty diagram
is taut; and in the plane without marked points a taut diagram has no loop.

The second part gives examples on the once-punctured plane: the core loop is taut; the kinked
loop, a limaçon round the marked point, has no trivial component and is not taut, since it is
homotopic to the core loop, which has fewer crossings; and the far loop, a circle that does not
surround the marked point, has no crossing and is not taut, since its loop is trivial.
-/

namespace CurveDiagram

open Set
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- A diagram is taut exactly when it is taut in the sense of the library. -/
theorem isTautDiagram_iff_isTaut : D.IsTautDiagram ↔ D.IsTaut := by
  simp only [IsTautDiagram, IsTaut, not_exists, not_and, not_lt]

/-- A taut diagram has at most as many crossings as every diagram homotopic to it. -/
theorem IsTautDiagram.ncard_cross_le (h : D.IsTautDiagram) (hD : D.Homotopic D') :
    D.cross.ncard ≤ D'.cross.ncard :=
  not_lt.1 fun hlt ↦ h.1 ⟨D', hD, hlt⟩

/-- No component of a taut diagram is trivial. -/
theorem IsTautDiagram.not_isTrivialComponent (h : D.IsTautDiagram)
    (c : Fin D.nA ⊕ Fin D.nL) : ¬ D.IsTrivialComponent c :=
  fun hc ↦ h.2 ⟨c, hc⟩

/-- Two taut diagrams that are homotopic to each other have the same number of crossings. -/
theorem IsTautDiagram.ncard_cross_eq (h : D.IsTautDiagram) (h' : D'.IsTautDiagram)
    (hD : D.Homotopic D') (hD' : D'.Homotopic D) : D.cross.ncard = D'.cross.ncard :=
  le_antisymm (h.ncard_cross_le hD) (h'.ncard_cross_le hD')

/-- A taut diagram that is homotopic to a diagram without crossings has no crossing. -/
theorem IsTautDiagram.cross_eq_empty (h : D.IsTautDiagram) (hD : D.Homotopic D')
    (h' : D'.cross = ∅) : D.cross = ∅ := by
  have hle := h.ncard_cross_le hD
  rw [h', ncard_empty, Nat.le_zero] at hle
  exact (Set.ncard_eq_zero D.doublePoints_finite).1 hle

/-- A diagram without crossings and without trivial components is taut. -/
theorem isTautDiagram_of_cross_eq_empty (h0 : D.cross = ∅)
    (h : ∀ c, ¬ D.IsTrivialComponent c) : D.IsTautDiagram :=
  ⟨fun ⟨D', _, hlt⟩ ↦ by
    rw [h0, ncard_empty] at hlt
    exact Nat.not_lt_zero _ hlt, fun ⟨c, hc⟩ ↦ h c hc⟩

/-- The empty diagram is taut. -/
theorem isTautDiagram_empty : (empty I S P).IsTautDiagram :=
  isTautDiagram_of_cross_eq_empty
    (eq_empty_iff_forall_notMem.2 fun _ ⟨a, _⟩ ↦ a.1.elim Fin.elim0 Fin.elim0)
    fun c ↦ c.elim Fin.elim0 Fin.elim0

end General

/-- In the plane without marked points a taut diagram has no loop: every loop is trivial. -/
theorem IsTautDiagram.nL_eq_zero_of_plane {D : CurveDiagram 𝓘(ℝ, ℂ) ℂ ∅}
    (h : D.IsTautDiagram) : D.nL = 0 := by
  by_contra hn
  exact h.2 ⟨.inr ⟨0, Nat.pos_of_ne_zero hn⟩,
    isTrivialComponent_of_segment D _ 0 fun _ _ _ ↦ by simp⟩

/-! ### The once-punctured plane -/

/-- The empty diagram on the once-punctured plane is taut. -/
theorem isTautDiagram_empty_puncturedPlane :
    (empty 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ)).IsTautDiagram :=
  isTautDiagram_empty

/-- The core loop of the once-punctured plane is taut. -/
theorem isTautDiagram_coreLoop : coreLoop.IsTautDiagram :=
  isTautDiagram_of_cross_eq_empty cross_coreLoop not_isTrivialComponent_coreLoop

/-- The kinked loop has no trivial component and is not taut: it has one crossing and is
homotopic to the core loop, which has none. -/
theorem not_isTautDiagram_kinkedLoop :
    (∀ c, ¬ kinkedLoop.IsTrivialComponent c) ∧ ¬ kinkedLoop.IsTautDiagram :=
  ⟨not_isTrivialComponent_kinkedLoop, fun h ↦ h.1 ⟨coreLoop, homotopic_kinkedLoop_coreLoop, by
    rw [cross_coreLoop, cross_kinkedLoop, ncard_empty, ncard_singleton]
    exact Nat.zero_lt_one⟩⟩

/-- The far loop has no crossing and is not taut: its loop is trivial. -/
theorem not_isTautDiagram_farLoop : farLoop.cross = ∅ ∧ ¬ farLoop.IsTautDiagram :=
  ⟨cross_farLoop, fun h ↦ h.2 ⟨.inr (0 : Fin 1), isTrivialComponent_farLoop _⟩⟩

end CurveDiagram
