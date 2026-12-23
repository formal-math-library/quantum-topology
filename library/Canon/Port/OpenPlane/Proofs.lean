import Canon.Lemmas.Port.Manifold.Surface.OpenPlane
import Canon.Port.OpenPlane.Statements

/-!
# Simply connected noncompact surfaces are planes: proof
-/

namespace Port

/-- A σ-compact surface has a countable base, and is a plane if it is simply connected and not
compact.

Route: Mathlib's `ChartedSpace.secondCountable_of_sigmaCompact`, and
`Port.HasPlaneCharts.nonempty_homeomorph_complex`, which exhausts the surface by embedded discs in
place of the classification of simply connected surfaces. -/
theorem secondCountable_and_nonempty_homeomorph_complex_proved {X : Type*} [TopologicalSpace X]
    [T2Space X] [SigmaCompactSpace X] [ChartedSpace ℂ X] :
    SecondCountableTopology X ∧
      (SimplyConnectedSpace X → ¬ CompactSpace X → Nonempty (X ≃ₜ ℂ)) :=
  ⟨ChartedSpace.secondCountable_of_sigmaCompact ℂ X, fun _ hnc =>
    (HasPlaneCharts.nonempty_homeomorph_complex
      (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) hnc).map Homeomorph.symm⟩

end Port
