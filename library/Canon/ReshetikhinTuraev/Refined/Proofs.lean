/-
Proofs of the refinements of the Reshetikhin–Turaev invariant.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians
import Canon.Bridge.Proofs.SpinModular.Link.RefinedStatements
import Canon.Bridge.Proofs.SpinModular.Link.Stabilised
import Canon.Bridge.Proofs.SpinModular.Link.StatementGrading
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.TensorCat.SphericalFusion
import Canon.ReshetikhinTuraev.Refined.Statements

/-!
# Refined Reshetikhin–Turaev invariants: proofs

The structures of a surgery are the solutions of its linking equations, the graded value of a
class does not depend on the gluing, degrees off the equations contribute zero, and so the values
of all classes sum to the invariant.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon.SpinModular

universe w v u

namespace ReshetikhinTuraev

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [TensorCat.IsFusion ℂ C]

/-- The generalised spin refinement of the Reshetikhin–Turaev invariant.

Route: structures are the solutions of the linking equations
(`SpinModular.existsUnique_meridianValues`, `SpinModular.existsUnique_structure_meridianValues`,
`SpinModular.natCard_sphereStructure`); a presentation with evaluations exists by
`Canon.SpinModular.exists_presentation_evaluation`. Departures: all finite abelian groups are
treated at once, not through cyclic factors, and neither Kirby moves of links with structures, the
reversal of components among them, nor the graded sliding property is used. Two gluings are compared
by the coloured pair invariance `Canon.RibbonValue.kirbyValue_eq_of_gluings`, Fourier inversion over
the braiding classes turning loops into degrees (`Canon.SpinModular.gradedValue_eq_of_class`,
`Canon.SpinModular.IsClassGradedValue.eq_pullback`). Degrees off the equations vanish
(`Canon.SpinModular.gradedValue_eq_zero`). The source finds this for unknots with framing `1` and
`-1` from a Hopf link and then unknots the components with Fenn–Rourke moves; here shifting the
colour of one component by an invertible object rescales the sum
(`Canon.SpinModular.sum_degree_eval_eq_zero`). So the values sum to the invariant
(`Canon.SpinModular.isInvariant_iff_eq_finsum`). The two normalisations differ by the nullity of the
linking matrix, the first Betti number (`Kirby.toNat_bettiNumber_add_inertia`). -/
theorem generalised_spin_refinement_proved (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular ℂ θ) (D : ℂ)
    (hD : D ^ 2 = TensorCat.gaussSum ℂ θ 1 * TensorCat.gaussSum ℂ θ (-1))
    {G : Type w} [CommGroup G] [Finite G] (γ : TensorCat.FusionGrading ℂ G C) (c : G)
    (hc : c * c = 1)
    (hγ : ∀ χ : G →* ℂˣ, ∃ a : TensorCat.SimpleClass C,
      (TensorCat.IsInvertible a.out ∧ ∀ b : TensorCat.SimpleClass C,
        (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
          ((χ (γ.deg b) : ℂˣ) : ℂ) • 𝟙 (a.out ⊗ b.out)) ∧
        γ.deg a = 1 ∧ TensorCat.twistScalar ℂ θ a.out = χ c) :
    (haveI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        Subtype.connectedSpace
          (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
      ∀ q₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3),
        Nat.card (Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) q₀ c) = 1) ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o),
      (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Kirby.IsSurgeryExterior L T M o g →
          (∀ σ : Manifold.GeneralisedSpinStructure o p₀ c,
            ∃! d : Fin m → G, ∀ i, σ.IsMeridianValue g T i (d i)) ∧
          (∀ (σ : Manifold.GeneralisedSpinStructure o p₀ c) (d : Fin m → G),
            (∀ i, σ.IsMeridianValue g T i (d i)) →
              ∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
                c ^ L.toLink.linkingMatrix L.framing i i) ∧
          ∀ d : Fin m → G,
            (∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
              c ^ L.toLink.linkingMatrix L.framing i i) →
              ∃! σ : Manifold.GeneralisedSpinStructure o p₀ c,
                ∀ i, σ.IsMeridianValue g T i (d i)) ∧
      Finite (Manifold.GeneralisedSpinStructure o p₀ c) ∧
      ∃ τ : Manifold.GeneralisedSpinStructure o p₀ c → ℂ,
        (∀ σ, IsStabilisedSpinValue ℂ θ γ.deg σ
          (D ^ ((AlgebraicTopology.bettiNumber 1 M).toNat + 1) * τ σ)) ∧
        (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
          (o' : Manifold.Orientation (𝓡 3) M') (p₀' : Manifold.OrientedFrameBundle o')
          (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (σ : Manifold.GeneralisedSpinStructure o p₀ c)
          (σ' : Manifold.GeneralisedSpinStructure o' p₀' c),
          o.Preserves o' Φ → σ.IsPullback Φ σ' →
          ∀ (m : ℕ)
            (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
            (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M')
            (d : Fin m → G) (F : ℂ),
            Kirby.IsSurgeryExterior L T M' o' g → (∀ i, σ'.IsMeridianValue g T i (d i)) →
              IsGradedEvaluation ℂ θ γ.deg L d F →
                let s := ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature
                τ σ = TensorCat.gaussSum ℂ θ (-1) ^ s * D ^ (-s - (m : ℤ) - 1) * F) ∧
        ∀ z : ℂ, IsInvariant ℂ θ D M o z ↔ z = ∑ᶠ σ, τ σ := by
  classical
  have hγ : IsSpinRefinable ℂ θ γ c := ⟨hC, ⟨hc, fun g hg => by_contra fun h =>
    have ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ h
    hχ (hg χ)⟩, hγ⟩
  have hF : TensorCat.IsFusion ℂ C := hC.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hC.1.2
  have : Canon.IsModularCategory ℂ C := hC.toOtherModular ℂ
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  have hD' := hD
  rw [hC.gaussSum_mul_gaussSum, TensorCat.otherSphericalDim_eq ℂ hC.1.2 hC.1 |>.symm] at hD'
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hC' : TensorCat.IsModular ℂ (TensorCat.otherTwist C) := htw.symm ▸ hC
  rw [← htw] at hD hγ ⊢
  have hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  have hdeg := isDegree_additiveDegree γ
  have hJ := exists_braidingClass_of_isSpinRefinable γ hγ
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  refine ⟨fun q₀ => SpinModular.natCard_sphereStructure hγ.2.1.1 q₀,
    fun M _ _ _ _ _ _ o p₀ => ?_⟩
  obtain ⟨hfin, hsum⟩ := isInvariant_iff_eq_finsum_spinRefinedValue hdeg (p₀ := p₀) hJ hC' hsimple
    hD' hγ.2.1.1
  have hD0 : D ≠ 0 := fun h0 => Canon.sphericalDim_ne_zero_of_isUnit_sMatrix
    (Canon.IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)) (by rw [← hD', h0]; ring)
  choose τ hτ using fun σ : Manifold.GeneralisedSpinStructure o p₀ c =>
    exists_isSpinRefinedValue (D := D) hdeg hγ.2.1.1 σ
  refine ⟨fun m L T g h => ⟨SpinModular.existsUnique_meridianValues h hγ.2.1.1,
      fun σ d hd => SpinModular.prod_zpow_meridianValues h hγ.2.1.1 σ hd,
      SpinModular.existsUnique_structure_meridianValues h hγ.2.1.1⟩,
    hfin, τ, fun σ => ?_, fun M' _ _ _ _ _ _ o' p₀' Φ σ σ' hΦ hσ m L T g d F hg hd hF => ?_,
    hsum τ hτ⟩
  · exact (isStabilisedSpinValue_iff _ hD0 γ.deg σ _).2 ⟨τ σ, hτ σ, rfl⟩
  · exact (isSpinRefinedValue_eq_of_isPullback hdeg hJ hC' hD' hγ.2.1.1 Φ hΦ hσ (hτ σ)
      ⟨m, L, T, g, d, F, hg, hd, hF, rfl⟩).trans
        (normalisedEvaluation_eq_gaussSum_zpow _ L D F hD0 hD.symm)

end ReshetikhinTuraev

end
