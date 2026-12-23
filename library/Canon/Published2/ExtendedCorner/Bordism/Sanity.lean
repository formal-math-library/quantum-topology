/-
Tests for extended bordisms with corners.
-/
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.BordismPresentation.Signature.Model.Good
import Canon.Lemmas.FurtherTheory.GraphTheory.ZigzagWeight
import Canon.Lemmas.Links2.ExtendedCorner.ClosedBordism
import Canon.Lemmas.Links2.ExtendedCorner.CylinderRelation
import Canon.Lemmas.Links2.ExtendedCorner.Defect
import Canon.Lemmas.Links2.ExtendedCorner.TorusLines
import Canon.Published2.ExtendedCorner.Bordism
import Canon.Published2.ExtendedCorner.Surface.Sanity
import Canon.Published2.ExtendedSurface.Basic
import Canon.Published2.TwoBordism.InteriorRelation.Sanity

/-!
# Tests for extended bordisms with corners

* Vertical composites exist, and the cylinder over an extended surface is a unit, also for the
  weights.
* Between componentwise extended surfaces it is enough to compare the weights component by
component.
* The mapping cylinder of a diffeomorphism relates the classes of its source and target that
  correspond under the diffeomorphism. The weights of the mapping cylinder of `(φ, n)` add up to the
  sum of `n`.
* For bordisms between closed surfaces the defect of the weights is that of the morphisms of closed
  extended surfaces.
* Three cylinders over the torus: with the lines of `a`, `b` and `a + b` as Lagrangian subspaces of
  the three copies of the torus the composite of cylinders with weight `0` has weight `1`.
-/

namespace Published2.ExtendedTwoBordismTests

open AlgebraicTopology BordismB Function Set Topology
open ExtendedTwoBordism ExtendedSurfaceBordismTests Manifold.FlatTorus

variable {M N : ClosedOrientedManifold 1} {S T U : ExtendedSurfaceBordism M N}

/-- **Value.** The mapping cylinder of `φ` relates a class `a` of the source to a class `b` of the
target when `a` is the pullback of `b` along `φ` and vanishes on the boundary. -/
theorem mem_interiorRelation_mappingCylinder_iff (φ : Bordism.Iso S.surface T.surface)
    (a : singularCohomologyB ℝ S.surface.carrier ℝ 1)
    (b : singularCohomologyB ℝ T.surface.carrier ℝ 1) :
    (a, b) ∈ TwoBordism.interiorRelation (mappingCylinder φ).toTwoBordism ↔
      a = singularCohomologyB.map ℝ ℝ 1 ⟨_, (CollarDiffeo.toDiffeomorph φ).continuous⟩ b ∧
        a ∈ Bordism.interiorCohomology S.surface 1 := by
  let f : C(S.surface.carrier, T.surface.carrier) :=
    ⟨_, (CollarDiffeo.toDiffeomorph φ).continuous⟩
  let g : C(T.surface.carrier, S.surface.carrier) :=
    ⟨_, (CollarDiffeo.toDiffeomorph φ).symm.continuous⟩
  have hg (c : singularCohomologyB ℝ S.surface.carrier ℝ 1) :
      singularCohomologyB.map ℝ ℝ 1 g c = b ↔ c = singularCohomologyB.map ℝ ℝ 1 f b := by
    constructor
    · rintro rfl
      rw [singularCohomologyB.map_map, show g.comp f = ContinuousMap.id _ from
        ContinuousMap.ext (CollarDiffeo.toDiffeomorph φ).symm_apply_apply,
        singularCohomologyB.map_id]
      rfl
    · rintro rfl
      rw [singularCohomologyB.map_map, show f.comp g = ContinuousMap.id _ from
        ContinuousMap.ext (CollarDiffeo.toDiffeomorph φ).apply_symm_apply,
        singularCohomologyB.map_id]
      rfl
  let W := BordismB.TwoBordism.cylinder S.surface
  let i : C(S.surface.carrier, W.carrier) :=
    (TwoBordism.horizontalInclusion W).comp ⟨Sum.inl, continuous_inl⟩
  let i' : C(S.surface.carrier, W.carrier) :=
    (TwoBordism.horizontalInclusion W).comp ⟨Sum.inr, continuous_inr⟩
  have h : (a, b) ∈ TwoBordism.interiorRelation (mappingCylinder φ).toTwoBordism ↔
      ∃ c, singularCohomologyB.map ℝ ℝ 1 (TwoBordism.verticalInclusion W) c = 0 ∧
        (singularCohomologyB.map ℝ ℝ 1 i c, singularCohomologyB.map ℝ ℝ 1 (i'.comp g) c) =
          (a, b) := Iff.rfl
  rw [h]
  refine Iff.trans ?_ (TwoBordism.InteriorRelationSanity.mem_interiorRelation_cylinder_iff S.surface
    (a, singularCohomologyB.map ℝ ℝ 1 f b))
  refine exists_congr fun c =>
    and_congr Iff.rfl (Prod.ext_iff.trans (Iff.trans ?_ Prod.ext_iff.symm))
  exact and_congr Iff.rfl ((singularCohomologyB.map_map 1 i' g c).symm ▸ hg _)

/-- **Property.** The weights of the mapping cylinder of `(φ, n)` add up to the sum of `n`. -/
theorem sum_weight_mappingCylinder (φ : Bordism.Iso S.surface T.surface)
    (n : ConnectedComponents S.surface.carrier → ℤ) :
    ∑ᶠ c, (mappingCylinder φ n).weight c = ∑ᶠ c, n c := by
  refine finsum_comp (continuous_snd (X := Icc (0 : ℝ) 1)).connectedComponentsMap ⟨?_, ?_⟩
  · refine ConnectedComponents.surjective_coe.forall₂.2 fun p q h => ?_
    have h1 : p.2 ∈ connectedComponent q.2 := ConnectedComponents.coe_eq_coe'.1 h
    exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_univ.prod
      isPreconnected_connectedComponent).subset_connectedComponent
        (s := univ ×ˢ connectedComponent q.2) ⟨trivial, mem_connectedComponent⟩ ⟨trivial, h1⟩)
  · exact ConnectedComponents.surjective_coe.forall.2 fun x =>
      ⟨ConnectedComponents.mk (⟨0, by simp⟩, x), rfl⟩

/-- **Value.** There is no defect when a cylinder is glued on. -/
theorem gluingDefect_cylinder (W : ExtendedTwoBordism S T) (A : Set T.surface.carrier) :
    gluingDefect W (cylinder T) A = 0 := by
  have hT := relationPreimage_cylinder T.isLagrangian.1
  refine FurtherTheory.GraphTheory.maslovIndexB_eq_zero_of_forall _ fun a _ b hb h => ?_
  exact T.isLagrangian.2.1 b hb.1 _ (hT.le h.1)

/-- **Value.** There is no defect over the empty part of the surface. -/
theorem gluingDefect_empty (W₁ : ExtendedTwoBordism S T) (W₂ : ExtendedTwoBordism T U) :
    gluingDefect W₁ W₂ ∅ = 0 := by
  refine FurtherTheory.GraphTheory.maslovIndexB_eq_zero_of_forall _ fun a _ b hb _ => ?_
  have h : b = 0 := Subtype.ext (((Bordism.InteriorCohomologyTests.supportedClasses_univ_empty
    T.surface 1).2.le hb.2 : (b : singularCohomologyB ℝ T.surface.carrier ℝ 1) ∈ ⊥))
  rw [h, map_zero, LinearMap.zero_apply]

/-- **Value.** Three Lagrangian subspaces of one surface make three extended surfaces with mapping
cylinders of the identity between them. If these are glued, the defect is the Maslov index of the
three subspaces. -/
theorem gluingDefect_refl (S : BordismB M N) {L₁ L₂ L₃ h₁ h₂ h₃} :
    gluingDefect (mappingCylinder (S := ⟨S, L₁, h₁⟩) (T := ⟨S, L₂, h₂⟩) (CollarDiffeo.refl S))
        (mappingCylinder (S := ⟨S, L₂, h₂⟩) (T := ⟨S, L₃, h₃⟩) (CollarDiffeo.refl S)) univ =
      (Bordism.interiorCupForm S).maslovIndexB (L₁.submoduleOf _) (L₂.submoduleOf _)
        (L₃.submoduleOf _) :=
  maslovIndexB_relation_cylinder S h₁.1 h₂.1 h₃.1

/-- **Link.** For bordisms between closed surfaces the defect is that of the morphisms of closed
extended surfaces. -/
theorem gluingDefect_closedExtendedSurface {S T U : ExtendedSurface} {V₁ : ExtendedBordismB S T}
    {V₂ : ExtendedBordismB T U}
    {W₁ : ExtendedTwoBordism (closedExtendedSurface S) (closedExtendedSurface T)}
    {W₂ : ExtendedTwoBordism (closedExtendedSurface T) (closedExtendedSurface U)}
    (e₁ : W₁.toTwoBordism.carrier ≃ₜ V₁.toBordismB.carrier)
    (e₂ : W₂.toTwoBordism.carrier ≃ₜ V₂.toBordismB.carrier)
    (h₁ : ∀ p, e₁ (TwoBordism.horizontalInclusion W₁.toTwoBordism p) =
      Sum.elim V₁.toBordismB.inEnd V₁.toBordismB.outEnd p)
    (h₂ : ∀ p, e₂ (TwoBordism.horizontalInclusion W₂.toTwoBordism p) =
      Sum.elim V₂.toBordismB.inEnd V₂.toBordismB.outEnd p) :
    gluingDefect W₁ W₂ univ = ExtendedSurface.gluingDefect (.of V₁) (.of V₂) :=
  (maslovIndexB_toBordism T _ _ _).trans
    (congrArg₂ (fun L L' => T.intersectionForm.maslovIndexB L T.lagrangian L')
      (relationImage_eq_pushLagrangian h₁ S.lagrangian)
      (relationPreimage_eq_pullLagrangian h₂ U.lagrangian))

/-- The sum over the components in the whole space is the sum over all components. -/
theorem finsum_mem_image_mk_univ {X : Type*} [TopologicalSpace X] (w : ConnectedComponents X → ℤ) :
    ∑ᶠ c ∈ ConnectedComponents.mk '' univ, w c = ∑ᶠ c, w c := by
  rw [image_univ, ConnectedComponents.surjective_coe.range_eq, finsum_mem_univ]

/-- **Property.** Two extended bordisms with a common surface have a vertical composite. -/
theorem exists_isVerticalGluing (W₁ : ExtendedTwoBordism S T) (W₂ : ExtendedTwoBordism T U) :
    ∃ (X : ExtendedTwoBordism S U) (j₁ : W₁.toTwoBordism.carrier → X.toTwoBordism.carrier)
      (j₂ : W₂.toTwoBordism.carrier → X.toTwoBordism.carrier), IsVerticalGluing W₁ W₂ X j₁ j₂ := by
  obtain ⟨X, j₁, j₂, h⟩ :=
    BordismB.TwoBordism.exists_isVerticalGluing W₁.toTwoBordism W₂.toTwoBordism
  let w (C : Set X.carrier) : ℤ := ∑ᶠ a ∈ ConnectedComponents.mk '' (j₁ ⁻¹' C), W₁.weight a +
    ∑ᶠ b ∈ ConnectedComponents.mk '' (j₂ ⁻¹' C), W₂.weight b -
      gluingDefect W₁ W₂ {p | j₁ (W₁.toTwoBordism.targetCollar (Manifold.halfLineMk 0, p)) ∈ C}
  by_cases hc : S.IsComponentwise ∧ T.IsComponentwise ∧ U.IsComponentwise
  · exact ⟨⟨X, fun c => w (ConnectedComponents.mk ⁻¹' {c})⟩, j₁, j₂,
      (isVerticalGluing_iff hc.1 hc.2.1 hc.2.2).2 ⟨h, fun c => rfl⟩⟩
  · classical
    obtain ⟨x⟩ : Nonempty X.carrier := by
      by_contra hX
      have h₁ (x : W₁.toTwoBordism.carrier) : False := hX ⟨j₁ x⟩
      have h₂ (x : W₂.toTwoBordism.carrier) : False := hX ⟨j₂ x⟩
      have hS : IsEmpty S.surface.carrier :=
        ⟨fun p => h₁ (TwoBordism.horizontalInclusion W₁.toTwoBordism (Sum.inl p))⟩
      have hT : IsEmpty T.surface.carrier :=
        ⟨fun p => h₁ (TwoBordism.horizontalInclusion W₁.toTwoBordism (Sum.inr p))⟩
      have hU : IsEmpty U.surface.carrier :=
        ⟨fun p => h₂ (TwoBordism.horizontalInclusion W₂.toTwoBordism (Sum.inr p))⟩
      exact hc ⟨ExtendedSurfaceBordism.isComponentwise_of_preconnectedSpace,
        ExtendedSurfaceBordism.isComponentwise_of_preconnectedSpace,
        ExtendedSurfaceBordism.isComponentwise_of_preconnectedSpace⟩
    refine ⟨⟨X, fun c => if c = ConnectedComponents.mk x then w univ else 0⟩, j₁, j₂, h, ?_,
      fun hS hT hU => absurd ⟨hS, hT, hU⟩ hc⟩
    refine (finsum_mem_image_mk_univ _).trans ?_
    exact (finsum_eq_single _ _ fun c hc => if_neg hc).trans (if_pos rfl)

/-- **Property.** Between componentwise extended surfaces it is enough that every component of the
composite has the right weight. The sum of all weights is then right, too. -/
theorem isVerticalGluing_iff (hS : S.IsComponentwise) (hT : T.IsComponentwise)
    (hU : U.IsComponentwise) {W₁ : ExtendedTwoBordism S T} {W₂ : ExtendedTwoBordism T U}
    {X : ExtendedTwoBordism S U} {j₁ : W₁.toTwoBordism.carrier → X.toTwoBordism.carrier}
    {j₂ : W₂.toTwoBordism.carrier → X.toTwoBordism.carrier} :
    IsVerticalGluing W₁ W₂ X j₁ j₂ ↔
      W₁.toTwoBordism.IsVerticalGluing W₂.toTwoBordism X.toTwoBordism j₁ j₂ ∧
        ∀ c : ConnectedComponents X.toTwoBordism.carrier,
          let C := (ConnectedComponents.mk ⁻¹' {c} : Set X.toTwoBordism.carrier)
          X.weight c = ∑ᶠ a ∈ ConnectedComponents.mk '' (j₁ ⁻¹' C), W₁.weight a +
            ∑ᶠ b ∈ ConnectedComponents.mk '' (j₂ ⁻¹' C), W₂.weight b -
              gluingDefect W₁ W₂
                {p | j₁ (TwoBordism.horizontalInclusion W₁.toTwoBordism (Sum.inr p)) ∈ C} :=
  ExtendedTwoBordism.isVerticalGluing_iff hS hT hU

/-- **Property.** The cylinder is a unit: gluing it on does not change the sum of the weights. -/
theorem sum_weight_of_isVerticalGluing_cylinder {W X : ExtendedTwoBordism S T}
    {j₁ : W.toTwoBordism.carrier → X.toTwoBordism.carrier}
    {j₂ : (cylinder T).toTwoBordism.carrier → X.toTwoBordism.carrier}
    (h : IsVerticalGluing W (cylinder T) X j₁ j₂) : ∑ᶠ c, X.weight c = ∑ᶠ c, W.weight c := by
  refine (finsum_mem_image_mk_univ _).symm.trans (h.2.1.trans ?_)
  rw [gluingDefect_cylinder, sub_zero]
  exact (congrArg₂ (· + ·) (finsum_mem_image_mk_univ _) (finsum_mem_zero _)).trans (add_zero _)

/-- **Property.** Between componentwise extended surfaces the cylinder does not change the weight of
any component. -/
theorem weight_of_isVerticalGluing_cylinder (hS : S.IsComponentwise) (hT : T.IsComponentwise)
    {W X : ExtendedTwoBordism S T}
    {j₁ : W.toTwoBordism.carrier → X.toTwoBordism.carrier}
    {j₂ : (cylinder T).toTwoBordism.carrier → X.toTwoBordism.carrier}
    (h : IsVerticalGluing W (cylinder T) X j₁ j₂) (p : W.toTwoBordism.carrier) :
    X.weight (ConnectedComponents.mk (j₁ p)) = W.weight (ConnectedComponents.mk p) := by
  obtain ⟨⟨⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, hseam⟩, -⟩, -⟩, hX⟩ :=
    (isVerticalGluing_iff hS hT hT).1 h
  obtain ⟨r, hr, hr₁, -⟩ := BordismPresentation.Signature.exists_continuous_of_images
    (hc₁.isClosedEmbedding hi₁) (hc₂.isClosedEmbedding hi₂) continuous_id
    (fun x => hcov.ge (mem_univ x)) (u := id)
    (v := fun q => W.toTwoBordism.targetCollar (Manifold.halfLineMk 0, q.2)) continuous_id
    (W.toTwoBordism.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_snd)) fun a b hab => by
        obtain ⟨y, rfl, rfl⟩ := (hseam a b).1 hab
        rfl
  have h1 : ConnectedComponents.mk ''
      (j₁ ⁻¹' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (j₁ p)})) =
        {ConnectedComponents.mk p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨p, rfl, rfl⟩)
    rintro _ ⟨a, ha, rfl⟩
    have h2 := congrArg hr.connectedComponentsMap (mem_singleton_iff.1 ha)
    simpa only [Continuous.connectedComponentsMap_mk, hr₁ _ _ rfl, id_eq,
      mem_singleton_iff] using h2
  refine (hX _).trans ?_
  rw [h1, finsum_mem_singleton, gluingDefect_cylinder, sub_zero]
  exact (congrArg _ (finsum_mem_zero _)).trans (add_zero _)

/-- **Value.** Let the mapping cylinders of the identity between three copies of the torus be glued,
where the Lagrangian subspaces are the lines of the two winding classes and of their sum. The
composite has the weight `1`. -/
theorem weight_torus (h₁ : windingClassOne ℝ ≠ 0) (h₂ : windingClassTwo ℝ ≠ 0)
    (h₃ : windingClassOne ℝ + windingClassTwo ℝ ≠ 0)
    {X : ExtendedTwoBordism (torusLine _ h₁) (torusLine _ h₃)} {j₁ j₂}
    (h : IsVerticalGluing (mappingCylinder (S := torusLine _ h₁) (T := torusLine _ h₂)
        (CollarDiffeo.refl (ClosedBordism.toBordism flatTorus)))
      (mappingCylinder (S := torusLine _ h₂) (T := torusLine _ h₃)
        (CollarDiffeo.refl (ClosedBordism.toBordism flatTorus))) X j₁ j₂)
    (c : ConnectedComponents X.toTwoBordism.carrier) : X.weight c = 1 := by
  have hT : ConnectedSpace (ClosedBordism.toBordism flatTorus).carrier :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have hI : PreconnectedSpace (Icc (0 : ℝ) 1 × (ClosedBordism.toBordism flatTorus).carrier) :=
    inferInstance
  obtain ⟨y⟩ := hT.toNonempty
  have hX := @preconnectedSpace_of_isVerticalGluing _ _ _ _ _ _ _ _ _ _ _ h.1 hI hI y
  have hC : (ConnectedComponents.mk ⁻¹' {c} : Set X.toTwoBordism.carrier) = univ :=
    eq_univ_of_forall fun p => Subsingleton.elim (ConnectedComponents.mk p) c
  have h0 := maslovIndexB_flatTorus 1 1
  simp only [one_smul, mul_one, Left.sign_neg, sign_one] at h0
  have hc {u} (hu : u ≠ 0) : (torusLine u hu).IsComponentwise :=
    @isComponentwise_of_connectedSpace _ _ (torusLine u hu) hT
  refine (((isVerticalGluing_iff (hc h₁) (hc h₂) (hc h₃)).1 h).2 c).trans ?_
  rw [hC]
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (finsum_mem_zero _) (finsum_mem_zero _))
    ((gluingDefect_refl (ClosedBordism.toBordism flatTorus)).trans h0)).trans ?_
  simp

end Published2.ExtendedTwoBordismTests
