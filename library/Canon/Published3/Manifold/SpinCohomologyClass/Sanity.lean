import Canon.Lemmas.Manifold.FlatTorusTwoSpin
import Canon.Lemmas.FurtherNotions.SpinReduction.ProjectivePlane
import Canon.Published3.Manifold.SpinCohomology
import Canon.Published3.Manifold.SpinCohomologyClass

/-!
# Tests for the spin structures as cohomology classes of the frame bundle

The zero class is not a spin structure. In dimension at least two the condition says that the value
of the class on a turn of a plane of one frame is not zero. The three-torus has a spin structure, and
the complex projective plane has none.
-/

namespace Published3.SpinCohomologyClass.Sanity

open AlgebraicTopology FundamentalGroup Manifold Module

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Non-example. The zero class is not a spin structure. -/
theorem not_zero [Nonempty M] (o : Manifold.Orientation I M) : ¬ IsSpinCohomologyClass
    (0 : singularCohomologyB (ZMod 2) (OrientedFrameBundle o) (ZMod 2) 1) := fun h =>
  h (Classical.arbitrary M) (map_zero _)

/-- Property. On a connected manifold a class is a spin structure exactly when its value on a loop
that turns a plane of a frame once around is `1`, for any one frame and plane. -/
theorem iff_evalLoop [ConnectedSpace M] {o : Manifold.Orientation I M} (p : OrientedFrameBundle o)
    {i j : Fin (finrank ℝ E)} (hij : i ≠ j)
    (w : singularCohomologyB (ZMod 2) (OrientedFrameBundle o) (ZMod 2) 1) :
    IsSpinCohomologyClass w ↔ singularCohomologyB.evalLoop (ZMod 2) (ZMod 2)
      (circleLoop (OrientedFrameBundle.rotationLoop p i j hij)) w = 1 := by
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p⟩, OrientedFrameBundle.joined⟩
  have hn : 2 ≤ finrank ℝ E := by
    have := Fin.val_ne_iff.2 hij
    omega
  obtain ⟨ξ, rfl⟩ := (signClass (OrientedFrameBundle o) p).surjective w
  obtain ⟨g, hg⟩ := exists_representsLoop p (OrientedFrameBundle.rotationLoop p i j hij)
  have h1 : ∀ u : ℤˣ, signBit (.ofMul u) = 1 ↔ u = -1 := by decide
  rw [← isSpinClass_iff hn, evalLoop_signClass ξ hg, h1]
  exact ⟨fun h => h p i j hij g hg, fun h q k l hkl g' hg' =>
    (OrientedFrameBundle.apply_eq_of_rotationLoop ξ hg' hg).trans h⟩

/-- Example. The three-torus has a spin structure. -/
theorem exists_flatTorus : ∃ w : singularCohomologyB (ZMod 2)
    (OrientedFrameBundle (FlatTorus.orientation 3)) (ZMod 2) 1, IsSpinCohomologyClass w := by
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  obtain ⟨q, -, p, -, -⟩ := FlatTorus.exists_rigidSpinStructure_three_loop_ne
  exact ⟨_, (spinCohomologyEquiv (by simp) p (q.spinStructure p)).2⟩

/-- Non-example. The complex projective plane has no spin structure, for either orientation. -/
theorem projectivePlane {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane}
    (p₀ : OrientedFrameBundle o)
    (w : singularCohomologyB (ZMod 2) (OrientedFrameBundle o) (ZMod 2) 1) :
    ¬ IsSpinCohomologyClass w := fun h =>
  have := FurtherNotions.ProjectivePlaneSpin.connectedSpace
  (FurtherNotions.ProjectivePlaneSpin.isEmpty_spinStructureB o p₀).false
    ((spinCohomologyEquiv (by simp) p₀).symm ⟨w, h⟩)

end Published3.SpinCohomologyClass.Sanity
