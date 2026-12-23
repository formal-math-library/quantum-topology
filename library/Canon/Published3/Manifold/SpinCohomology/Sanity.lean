import Canon.Lemmas.Manifold.FlatTorusTwoSpin
import Canon.Manifold.SpinStructure.Sanity
import Canon.Published3.Manifold.SpinCohomology

/-!
# Tests for the cohomology class of a spin structure

The class has the value `1` on the loops of frames where the spin structure is `-1`, and no other
class has this property. The three-sphere has one such class and the three-torus has several.
-/

namespace Published3.SpinCohomology.Sanity

open AlgebraicTopology FundamentalGroup Manifold Module

/-- Property. The value of the class on a closed curve of frames is `1` if the spin structure is
`-1` on the curve and `0` if it is `1`. -/
theorem evalLoop_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [ConnectedSpace M] {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o}
    (hn : 2 ≤ finrank ℝ E) (σ : SpinStructureB o p₀) {γ : C(Circle, OrientedFrameBundle o)}
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} (hg : RepresentsLoop g γ) :
    singularCohomologyB.evalLoop (ZMod 2) (ZMod 2) (circleLoop γ) (spinCohomologyEquiv hn p₀ σ).1 =
      if σ.1 g = 1 then 0 else 1 :=
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  evalLoop_signClass σ.1 hg

/-- Property. A cohomology class with these values on all closed curves of frames is the class of
the spin structure. -/
theorem eq_of_evalLoop_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [ConnectedSpace M] {o : Manifold.Orientation I M}
    {p₀ : OrientedFrameBundle o} (hn : 2 ≤ finrank ℝ E) (σ : SpinStructureB o p₀)
    (w : singularCohomologyB (ZMod 2) (OrientedFrameBundle o) (ZMod 2) 1)
    (hw : ∀ (γ : C(Circle, OrientedFrameBundle o)) (g : FundamentalGroup _ p₀),
      RepresentsLoop g γ → singularCohomologyB.evalLoop (ZMod 2) (ZMod 2) (circleLoop γ) w =
        if σ.1 g = 1 then 0 else 1) :
    w = (spinCohomologyEquiv hn p₀ σ).1 := by
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨ξ, rfl⟩ := (signClass (OrientedFrameBundle o) p₀).surjective w
  refine congrArg (signClass (OrientedFrameBundle o) p₀) (MonoidHom.ext fun g => ?_)
  obtain ⟨μ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨L, hL⟩ := exists_circleMap μ
  have h1 := representsLoop_fromPath μ L hL
  exact signBit.injective ((evalLoop_signClass ξ h1).symm.trans (hw L _ h1))

attribute [local instance] connectedSpace_sphere

/-- Example. The three-sphere has exactly one spin structure in the form of a cohomology class. -/
theorem natCard_sphere_three (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    Nat.card {w : singularCohomologyB (ZMod 2)
      (OrientedFrameBundle (sphereOrientation 3)) (ZMod 2) 1 // IsSpinCohomologyClass w} = 1 :=
  (Nat.card_congr (spinCohomologyEquiv (by simp) p₀)).symm.trans
    (SpinStructureB.natCard_sphere_three p₀)

/-- Example. The three-torus has two different spin structures in the form of cohomology classes:
they differ on a loop of frames. -/
theorem exists_ne_flatTorus :
    ∃ w w' : singularCohomologyB (ZMod 2)
        (OrientedFrameBundle (FlatTorus.orientation 3)) (ZMod 2) 1,
      IsSpinCohomologyClass w ∧ IsSpinCohomologyClass w' ∧ w ≠ w' := by
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  obtain ⟨q, q', p, γ, h⟩ := FlatTorus.exists_rigidSpinStructure_three_loop_ne
  have hn : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  refine ⟨_, _, (spinCohomologyEquiv hn p (q.spinStructure p)).2,
    (spinCohomologyEquiv hn p (q'.spinStructure p)).2, fun e => h ?_⟩
  exact DFunLike.congr_fun (congrArg Subtype.val ((spinCohomologyEquiv hn p).injective
    (Subtype.ext e))) (fromPath (Path.Homotopic.Quotient.mk γ))

end Published3.SpinCohomology.Sanity
