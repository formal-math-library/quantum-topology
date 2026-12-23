/-
Proof of the cohomological refinement.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians
import Canon.Bridge.Proofs.SpinModular.Link.RefinedStatements
import Canon.Bridge.Proofs.SpinModular.Link.StatementGrading
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.TensorCat.SphericalFusion
import Canon.Lemmas.ReshetikhinTuraev.NormalisedEvaluation
import Canon.ReshetikhinTuraev.Refined.Statements

/-!
# The cohomological refinement: proof

The degrees of a surgery that come from cohomology classes carry all of the invariant.

## Main results

* `ReshetikhinTuraev.cohomological_refinement_proved`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon.SpinModular

universe w v u

namespace ReshetikhinTuraev

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [TensorCat.IsFusion ℂ C]

/-- The cohomological refinement of the Reshetikhin–Turaev invariant.

Route: every character is realised as the S-matrix is invertible
(`Canon.SpinModular.exists_realisesCharacter`), and twist one puts these objects in degree zero
(`Canon.SpinModular.exists_braidingClass_of_twist_one`). Classes are frame classes vanishing on
turns (`SpinModular.existsUnique_cohomologyClass`), so the case `c = 0` of the generalised
refinement applies, where no Kirby moves of links with classes are used: the value of a class is an
invariant by `Canon.SpinModular.isCohomologyRefinedValue_eq_of_homeomorph`, a homeomorphism being
replaced by a diffeomorphism (`SpinModular.exists_diffeomorph_cohomologyClass`), and the values sum
to the invariant by `Canon.SpinModular.isInvariant_iff_eq_finsum_cohomologyRefinedValue`. Degrees
of no class vanish by `SpinModular.exists_hom_meridianClassValues` and
`Canon.SpinModular.gradedValue_eq_zero`. For an unknot with framing 1 or -1 this is the lemma on
which the published proof is based; there a component of a Hopf link is slid over the other, here a
colour is shifted by an invertible object (`Canon.SpinModular.sum_degree_eval_eq_zero`). -/
theorem cohomological_refinement_proved (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular ℂ θ) (D : ℂ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) {G : Type w} [CommGroup G] [Finite G]
    (γ : TensorCat.FusionGrading ℂ G C)
    (hγ : ∀ (χ : G →* ℂˣ) (a : TensorCat.SimpleClass C),
      (TensorCat.IsInvertible a.out ∧ ∀ b : TensorCat.SimpleClass C,
        (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
          ((χ (γ.deg b) : ℂˣ) : ℂ) • 𝟙 (a.out ⊗ b.out)) →
      TensorCat.twistScalar ℂ θ a.out = 1) :
    (∀ χ : G →* ℂˣ, ∃ a : TensorCat.SimpleClass C,
      TensorCat.IsInvertible a.out ∧ ∀ b : TensorCat.SimpleClass C,
        (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
          ((χ (γ.deg b) : ℂˣ) : ℂ) • 𝟙 (a.out ⊗ b.out)) ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (x₀ : M),
      Finite (FundamentalGroup M x₀ →* G) ∧
      (∀ h : FundamentalGroup M x₀ →* G, ∃ (m : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : ℂ), Kirby.IsSurgeryExterior L T M o g ∧
          (∀ i, Kirby.IsMeridianClassValue h g T i (d i)) ∧ IsGradedEvaluation ℂ θ γ.deg L d F) ∧
      (∃ τ : (FundamentalGroup M x₀ →* G) → ℂ,
        (∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
          (o' : Manifold.Orientation (𝓡 3) M') (f : M ≃ₜ M')
          (h : FundamentalGroup M x₀ →* G) (h' : FundamentalGroup M' (f x₀) →* G),
          o.HomeomorphPreserves o' f → h'.comp (FundamentalGroup.map (f : C(M, M')) x₀) = h →
          ∀ (m : ℕ)
            (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
            (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M')
            (d : Fin m → G) (F : ℂ), Kirby.IsSurgeryExterior L T M' o' g →
              (∀ i, Kirby.IsMeridianClassValue h' g T i (d i)) →
              IsGradedEvaluation ℂ θ γ.deg L d F →
                let s := ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature
                τ h = TensorCat.gaussSum ℂ θ (-1) ^ s * D ^ (-s - (m : ℤ) - 1) * F) ∧
        ∀ z : ℂ, IsInvariant ℂ θ D M o z ↔ z = ∑ᶠ h, τ h) ∧
      ∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : ℂ),
        Kirby.IsSurgeryExterior L T M o g →
          (¬ ∃ h : FundamentalGroup M x₀ →* G, ∀ i, Kirby.IsMeridianClassValue h g T i (d i)) →
            IsGradedEvaluation ℂ θ γ.deg L d F → F = 0 := by
  classical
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
  have hΔ := (hC.gaussSum_mul_gaussSum ℂ).trans hD.symm
  rw [TensorCat.otherSphericalDim_eq ℂ hC.1.2 hC.1 |>.symm] at hD
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hC' : TensorCat.IsModular ℂ (TensorCat.otherTwist C) := htw.symm ▸ hC
  rw [← htw] at hγ hΔ ⊢
  have hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  have hdeg := isDegree_additiveDegree γ
  have hS := Canon.IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_braidingClass_of_twist_one hS γ hγ
  have hJ0 : ∀ χ : AddChar (Additive G) ℂ, Canon.twistScalar ℂ (J χ).rep = χ 0 := fun χ =>
    (hJ3 χ).trans χ.map_zero_eq_one.symm
  refine ⟨exists_realisesCharacter hS γ, fun M _ _ _ _ _ _ o x₀ => ?_⟩
  obtain ⟨hfin, hsum⟩ := isInvariant_iff_eq_finsum_cohomologyRefinedValue hdeg (o := o)
    ⟨J, hJ1, hJ2, hJ0⟩ hC' hsimple hD x₀
  have hD0 : D ≠ 0 := fun h0 => Canon.sphericalDim_ne_zero_of_isUnit_sMatrix hS
    (by rw [← hD, h0]; ring)
  choose τ hτ using fun h : FundamentalGroup M x₀ →* G =>
    exists_isCohomologyRefinedValue (D := D) (o := o) hdeg h
  refine ⟨hfin, fun h => ?_, ⟨τ, fun M' _ _ _ _ _ _ o' f h h' hf hh m L T g d F hg hd hF =>
    (isCohomologyRefinedValue_eq_of_homeomorph hdeg ⟨J, hJ1, hJ2, hJ0⟩ hC' hD f hf hh (hτ h)
      ⟨m, L, T, g, d, F, hg, hd, hF, rfl⟩).trans
        (normalisedEvaluation_eq_gaussSum_zpow _ L D F hD0 hΔ), hsum τ hτ⟩,
    fun m L T g d F hex hno hev => ?_⟩
  · obtain ⟨m, L, T, g, d, F, hg, hd, hF, -⟩ := hτ h
    exact ⟨m, L, T, g, d, F, hg, hd, hF⟩
  obtain ⟨L₀, v, hv, -, -, hmat, rfl⟩ := exists_weightedValue_of_isGradedEvaluation hdeg hev
  set F₀ : Canon.SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  have hzero := gradedValue_eq_zero hS hdeg J hJ1 0 hJ2 hJ0 D
    (L := F₀) (fun i => -Additive.ofMul (d i)) fun h => hno
      (SpinModular.exists_hom_meridianClassValues hex x₀ fun i => by
        have h' := h i
        rw [smul_zero, add_zero] at h'
        simp only [smul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h'
        refine ((SpinModular.prod_zpow_eq_iff _ d (0 : ℤ) 1).2 ?_).trans (zpow_zero 1)
        rw [hmat, zero_smul]
        exact h')
  refine (mul_eq_zero.1 hzero).resolve_left ?_
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hD0)) (zpow_ne_zero _ (div_ne_zero
    (Canon.gaussSumInv_ne_zero hS) hD0))

end ReshetikhinTuraev

end
