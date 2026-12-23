/-
The skein algebra at `1` of a surface of finite type is the ring of characters.
-/
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Lemmas.Links2.Proofs.Skein.ClassicalShadow
import Canon.Lemmas.Links2.Proofs.Spin.SpinStructure
import Canon.Skein.AzumayaLocus.Proofs.Threading

/-!
# The skein algebra at `1` and the characters

Every spin structure of a surface of finite type identifies its skein algebra at `1` with the
coordinate ring of the characters of the fundamental group.

## Main results

* `Skein.OtherBridge.exists_algEquiv_isSpinTraceHom`: for curves with vector fields.
* `Skein.SkeinAlgebra.exists_algEquiv_of_spinStructure`: for bands.
-/

open scoped Manifold ContDiff
open CharacterVariety

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [ConnectedSpace F] [BoundarylessManifold I F]

/-- At every nonzero tangent vector of a surface of finite type there is a spin structure, and every
spin structure there identifies the skein algebra at `1` with the coordinate ring of the characters
by its trace homomorphism. -/
theorem OtherBridge.exists_algEquiv_isSpinTraceHom (hF : Canon.IsFiniteTypeSurface I F)
    (o : Canon.ManifoldOrientation I F) (x : F) (v₀ : Canon.NonzeroTangent I F) :
    Nonempty (Canon.SpinStructure v₀) ∧ ∀ σ : Canon.SpinStructure v₀,
      ∃ e : Canon.SkeinAlgebra o ℂ 1 ≃ₐ[ℂ]
          Canon.CharacterVariety.coordinateRing (FundamentalGroup F x),
        Canon.SkeinAlgebra.IsSpinTraceHom x σ e.toAlgHom := by
  have : LocallyPathConnectedSpace F := Canon.locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  -- a sign of framed links, and a spin structure that it gives
  obtain ⟨η, hη, hηc⟩ := Canon.Skein.exists_isFlipSign (o.prod Canon.TQFT.circleOrientation)
    (by simp [hF.1])
  obtain ⟨s, hs, hsc, σ₀, hσ₀⟩ := Canon.Skein.exists_flipSign_spinStructure hF.1 o v₀ hη hηc
  -- the identification at `-1`
  have : Group.FG (FundamentalGroup F x) := hF.fundamentalGroup_fg x
  have : IsReduced (Canon.CharacterVariety.characterRing (FundamentalGroup F x)) :=
    Canon.CharacterVariety.Relator.isReduced_characterRing_of_surfaceGroup
      ((hF.isFreeGroup_or_orientableWord o x).imp_right .inl)
  obtain ⟨φ, hφ⟩ := Canon.SkeinAlgebra.exists_algEquiv_characterRing hF.1 o x
  obtain ⟨θ, hθ⟩ :=
    Canon.CharacterVariety.exists_equiv_coordinateRing (G := FundamentalGroup F x)
  refine ⟨⟨σ₀⟩, Canon.SkeinAlgebra.exists_algEquiv_isSpinTraceHom hF.1 hs hsc σ₀ hσ₀ (φ.trans θ)
    fun γ g hg => ?_⟩
  have h : φ (γ.skein o ℂ (-1)) = -Canon.CharacterVariety.traceElement _ g :=
    (hφ γ.flatLift (fun _ => g) fun _ => hg).trans <|
      show (-1 : Canon.CharacterVariety.characterRing (FundamentalGroup F x)) ^ 1 *
        ∏ _ : Fin 1, _ = _ by rw [Fin.prod_univ_one, pow_one, neg_one_mul]
  rw [AlgEquiv.trans_apply, h, map_neg, ← hθ]
  rfl

open Published2.Links Published2.Links.SkeinAlgebra in
/-- Every spin structure of a surface of finite type identifies the skein algebra at `1` with the
coordinate ring of the characters: a simple closed curve goes to its trace function times the value
of the spin structure on its tangent lift. -/
theorem SkeinAlgebra.exists_algEquiv_of_spinStructure [Fact (Module.finrank ℝ E = 2)]
    [SecondCountableTopology F] (o : Manifold.Orientation I F)
    (hF : Canon.IsFiniteTypeSurface I F) (x₀ : F) {v₀ : Manifold.PuncturedTangentBundle I F}
    (ξ : Surface.SpinStructureB I F v₀) :
    ∃ ψ : SkeinModule (thickenedOrientation o) ℂ 1 ≃ₐ[ℂ]
        characterCoordinateRing (FundamentalGroup F x₀),
      ∀ c : C(Circle, F), Function.Injective c →
        ∀ (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => c (Circle.exp t)))
          (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0)
          (γ : FundamentalGroup F x₀)
          (h : FundamentalGroup (Manifold.PuncturedTangentBundle I F) v₀),
          FundamentalGroup.RepresentsLoop γ c →
          FundamentalGroup.RepresentsLoop h
            (Manifold.PuncturedTangentBundle.tangentLift c hc hreg) →
          (ψ (curveClass o ℂ 1 (Set.range c)) :
              characterSet (FundamentalGroup F x₀) → ℂ) =
            ((ξ.toMonoidHom h : ℤˣ) : ℤ) • traceFunction γ := by
  have hE : Module.finrank ℝ E = 2 := Fact.out
  obtain ⟨e, -, -, he⟩ := (OtherBridge.exists_algEquiv_isSpinTraceHom hF o.toOther x₀ v₀).2
    ((Spin.spinStructureEquiv v₀).symm ξ)
  refine ⟨(OtherBridge.skeinAlgebraEquiv ℂ 1 o hE).symm.trans e,
    fun c hinj hc hreg γ h hγ hh => ?_⟩
  let δ := curveOfCircle c hinj hc hreg
  have hδ : Surface.onCircle δ = c := onCircle_curveOfCircle hinj hc hreg
  have hv : Surface.tangentLift δ = Manifold.PuncturedTangentBundle.tangentLift c hc hreg :=
    ContinuousMap.ext fun z => Subtype.ext
      (congrArg (fun f => Manifold.PuncturedTangentBundle.circleVelocity f z) hδ)
  have key : OtherBridge.skeinAlgebraEquiv ℂ 1 o hE (δ.skein o.toOther ℂ 1) =
      curveClass o ℂ 1 (Set.range c) :=
    (OtherBridge.algEquivOfThickens_skein o _ _ δ).trans
      (congrArg (curveClass o ℂ 1) ((Surface.range_onCircle δ).symm.trans (congrArg Set.range hδ)))
  rw [← key]
  refine (congrArg (fun y => (e y).1) (AlgEquiv.symm_apply_apply _ _)).trans ?_
  exact (he δ γ h ((Topology.loopRepresents_iff_representsLoop fun _ => rfl).2 hγ)
    ((Surface.loopRepresents_velocityLift_iff δ).2 (hv ▸ hh))).trans
      (Int.cast_smul_eq_zsmul ℂ _ _)

end Skein
