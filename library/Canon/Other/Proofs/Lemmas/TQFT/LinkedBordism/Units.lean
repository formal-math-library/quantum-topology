import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Shrink
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Weights

/-!
# Gluing cylinders to linked bordisms

The link of a linked bordism stays clear of a short piece of each collar, and a cylinder absorbed
inside that piece does not move it. So gluing the cylinder of a diffeomorphism that keeps the
Lagrangians reparametrises an end, and identity cylinders are units.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.LinkedBordism

variable {S T S' T' : ExtendedSurface}

/-- The linked bordism with its outgoing end reparametrised. -/
def postcomp (M : LinkedBordism S T) (φ : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hφ : IsOrientationPreserving T.surface.orientation T'.surface.orientation φ) :
    LinkedBordism S T' where
  bordism := M.bordism.postcomp φ hφ
  weight := M.weight
  link := M.link
  link_subset_interior := M.link_subset_interior

/-- The linked bordism with its incoming end reparametrised. -/
def precomp (φ : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hφ : IsOrientationPreserving S'.surface.orientation S.surface.orientation φ)
    (M : LinkedBordism S T) : LinkedBordism S' T where
  bordism := M.bordism.precomp φ hφ
  weight := M.weight
  link := M.link
  link_subset_interior := M.link_subset_interior

/-- Near the link a short piece of a collar at the boundary is avoided. -/
theorem exists_height (M : LinkedBordism S T) {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {c : Y × EuclideanHalfSpace 1 → M.bordism.carrier} (hc : Continuous c)
    (h₀ : ∀ y, ¬(collarModel 2).IsInteriorPoint (c (y, 0))) :
    ∃ δ > 0, ∀ x ∈ M.link.image,
      ∀ᶠ w in 𝓝 x, ∀ p : Y × EuclideanHalfSpace 1, c (p.1, Manifold.shrinkCoord δ p.2) ≠ w := by
  have hU : IsOpen (M.link.image)ᶜ := by
    rw [M.link.image_eq_iUnion, isOpen_compl_iff]
    exact isClosed_iUnion_of_finite M.link.isClosed_range_curve
  obtain ⟨ε, hε, h⟩ := Manifold.exists_collar_subset hc hU
    fun y hy => h₀ y (M.link_subset_interior hy)
  refine ⟨ε / 2, by linarith, fun x hx => ?_⟩
  let K : Set M.bordism.carrier := c '' {p | Manifold.halfLineCoord p.2 ≤ ε / 2}
  have hK : IsClosed K := by
    refine (IsCompact.image ?_ hc).isClosed
    have hz : IsCompact (Manifold.halfLineMk '' Icc 0 (ε / 2)) :=
      isCompact_Icc.image Manifold.continuous_halfLineMk
    refine (isCompact_univ.prod hz).of_isClosed_subset
      (isClosed_le (Manifold.continuous_halfLineCoord.comp continuous_snd) continuous_const)
      fun p hp => ⟨mem_univ _, _, ⟨Manifold.halfLineCoord_nonneg _, hp⟩,
        Manifold.halfLineMk_coord _⟩
  have hxK : x ∉ K := fun ⟨p, hp, hpx⟩ =>
    h p.1 p.2 (lt_of_le_of_lt hp (by linarith)) (hpx ▸ hx)
  filter_upwards [hK.isOpen_compl.mem_nhds hxK] with w hw p hp
  exact hw ⟨_, (Manifold.halfLineCoord_shrinkCoord_lt (by linarith) _).le, hp⟩

/-- Gluing the cylinder of any diffeomorphism reparametrises the outgoing end, up to the weight. -/
theorem isEquivalent_comp_cylinder (M : LinkedBordism S T)
    (φ : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hφ : IsOrientationPreserving T.surface.orientation T'.surface.orientation φ) :
    (M.comp (cylinder φ hφ)).IsEquivalent
      { M.postcomp φ hφ with weight := (M.comp (cylinder φ hφ)).weight } := by
  refine IsEquivalent.symm ?_
  let G : Manifold.CollarGluing (𝓡 2) T.surface.carrier M.bordism.carrier
      (T.surface.carrier × Icc (0 : ℝ) 1) := M.bordism.gluing (Bordism.cylinder φ hφ)
  have hG : G.collar₂ = Manifold.cylinderCollarBot T.surface.carrier := rfl
  obtain ⟨δ, hδ, hclear⟩ := M.exists_height M.bordism.isOpenEmbedding_outCollar.continuous
    fun y hy => (notMem_zeroSections M.bordism hy).2 ⟨y, rfl⟩
  let Φ : (M.postcomp φ hφ).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M.comp (cylinder φ hφ)).bordism.carrier := G.absorbInl hG hδ
  refine isEquivalent_of_support_eq rfl Φ
    (Manifold.CollarGluing.isOrientationPreserving_absorbInl hG hδ
      (hc₁ := M.bordism.isOrientationPreserving_gluing₁ (Bordism.cylinder φ hφ))
      (hc₂ := M.bordism.isOrientationReversing_gluing₂ (Bordism.cylinder φ hφ)))
    (fun x => G.eventually_absorbInl_left hG hδ M.bordism.isOpenEmbedding_inCollar.continuous
      (fun x' hx' => disjoint_left.1 M.bordism.disjoint_collars ⟨(x', 0), rfl⟩ hx') x)
    (fun y => ?_) ?_
  · have hm : Tendsto (Prod.map φ.symm id : T'.surface.Collar → T.surface.Collar) (𝓝 (y, 0))
        (𝓝 (φ.symm y, 0)) :=
      (φ.symm.continuous.prodMap continuous_id).tendsto' _ _ rfl
    exact hm.eventually (G.eventually_absorbInl_collar hG hδ (φ.symm y))
  · rw [support_comp, support_cylinder, image_empty, union_empty]
    refine image_tangentMap_congr fun v hv => ?_
    filter_upwards [hclear _ ⟨v, hv, rfl⟩] with w hw
    exact congrArg (G.shrink₁Diffeomorph hδ)
      (Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hw p hp)

/-- Gluing the cylinder of a diffeomorphism that keeps the Lagrangians reparametrises the outgoing
end. -/
theorem comp_cylinder (M : LinkedBordism S T)
    (φ : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hφ : IsOrientationPreserving T.surface.orientation T'.surface.orientation φ)
    (h : ExtendedSurface.PreservesLagrangian φ) :
    (M.comp (cylinder φ hφ)).IsEquivalent (M.postcomp φ hφ) := by
  have h₂ := M.isEquivalent_comp_cylinder φ hφ
  rwa [show (M.comp (cylinder φ hφ)).weight = M.weight from
    WeightedBordism.weight_comp_cylinder h M.toWeightedBordism] at h₂

/-- Gluing the cylinder of a diffeomorphism that keeps the Lagrangians reparametrises the incoming
end. -/
theorem cylinder_comp (φ : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hφ : IsOrientationPreserving S'.surface.orientation S.surface.orientation φ)
    (h : ExtendedSurface.PreservesLagrangian φ) (M : LinkedBordism S T) :
    ((cylinder φ hφ).comp M).IsEquivalent (precomp φ hφ M) := by
  refine IsEquivalent.symm ?_
  let W := M.bordism.precomp φ hφ
  let G₀ : Manifold.CollarGluing (𝓡 2) S'.surface.carrier (S'.surface.carrier × Icc (0 : ℝ) 1)
      M.bordism.carrier :=
    { collar₁ := Manifold.cylinderCollarTop S'.surface.carrier
      collar₂ := W.inCollar
      injective₁ := Manifold.cylinderCollarTop_injective
      injective₂ := W.isOpenEmbedding_inCollar.injective
      isLocalDiffeomorph₁ := Manifold.isLocalDiffeomorph_cylinderCollarTop
      isLocalDiffeomorph₂ := W.isLocalDiffeomorph_inCollar
      isClosed₁ := (isCompact_range (Manifold.isOpenEmbedding_cylinderCollarTop.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed
      isClosed₂ := (isCompact_range (W.isOpenEmbedding_inCollar.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed }
  let G₁ : Manifold.CollarGluing (𝓡 2) S.surface.carrier (S'.surface.carrier × Icc (0 : ℝ) 1)
      M.bordism.carrier := (Bordism.cylinder φ hφ).gluing M.bordism
  have hR : Manifold.CollarGluing.IsReparam G₀ G₁ φ := by
    refine ⟨fun p => ?_, fun p => rfl⟩
    change Manifold.cylinderCollarTop S'.surface.carrier p =
      Manifold.cylinderCollarTop S'.surface.carrier (φ.symm (φ p.1), p.2)
    rw [φ.symm_apply_apply]
  have hG : G₀.collar₁ = Manifold.cylinderCollarTop S'.surface.carrier := rfl
  have hc₁ : IsOrientationPreserving (-S'.surface.collarOrientation)
      S'.surface.cylinderOrientation G₀.collar₁ := fun p =>
    preservesOrientationAt_neg_left_iff.2
      (Bordism.isOrientationReversing_cylinderCollarTop S'.surface p)
  have hc₂ : IsOrientationReversing (-S'.surface.collarOrientation) M.bordism.orientation
      G₀.collar₂ :=
    isOrientationPreserving_neg_neg_iff.2 W.isOrientationPreserving_inCollar
  obtain ⟨δ, hδ, hclear⟩ := M.exists_height W.isOpenEmbedding_inCollar.continuous
    fun y hy => (notMem_zeroSections M.bordism hy).1 ⟨φ y, rfl⟩
  let Φ : (precomp φ hφ M).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      ((cylinder φ hφ).comp M).bordism.carrier := (G₀.absorbInr hG hδ).trans hR.diffeomorph
  refine isEquivalent_of_support_eq
    (WeightedBordism.weight_cylinder_comp h M.toWeightedBordism).symm Φ
    ((hR.isOrientationPreserving_diffeomorph (a₁ := hc₁) (a₂ := hc₂)
      (b₁ := (Bordism.cylinder φ hφ).isOrientationPreserving_gluing₁ M.bordism)
      (b₂ := (Bordism.cylinder φ hφ).isOrientationReversing_gluing₂ M.bordism)).comp
      (Manifold.CollarGluing.isOrientationPreserving_absorbInr hG hδ (hc₁ := hc₁) (hc₂ := hc₂))
      (hR.diffeomorph.mdifferentiable (by simp)) ((G₀.absorbInr hG hδ).mdifferentiable (by simp)))
    (fun x => (G₀.eventually_absorbInr_collar hG hδ x).mono fun p hp => congrArg hR.toFun hp)
    (fun z => (G₀.eventually_absorbInr_left hG hδ M.bordism.isOpenEmbedding_outCollar.continuous
      (fun z' hz' => disjoint_left.1 W.disjoint_collars hz' ⟨(z', 0), rfl⟩) z).mono
        fun p hp => congrArg hR.toFun hp)
    ?_
  rw [support_comp, support_cylinder, image_empty, empty_union]
  refine image_tangentMap_congr fun v hv => ?_
  filter_upwards [hclear _ ⟨v, hv, rfl⟩] with w hw
  exact congrArg (fun q => hR.toFun (G₀.shrink₂Diffeomorph hδ q))
    (Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hw p hp)

/-- The identity keeps the Lagrangian. -/
theorem preservesLagrangian_refl (S : ExtendedSurface) :
    ExtendedSurface.PreservesLagrangian (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (S := S)
      (T := S) := fun v => by
  rw [show RealFirstCohomology.map
      ⟨(Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).symm,
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).symm.continuous⟩ v = v from
    RealFirstCohomology.map_id_apply v]

/-- The identity cylinder is a unit on the right. -/
theorem comp_cylinder_refl (M : LinkedBordism S T) :
    (M.comp (cylinder (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)
      (isOrientationPreserving_id T.surface.orientation))).IsEquivalent M :=
  (M.comp_cylinder _ _ (preservesLagrangian_refl T)).trans
    (isEquivalent_of_support_eq rfl (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
      (fun _ => .rfl) (fun _ => .rfl) (by
        show tangentMap (collarModel 2) (collarModel 2) id '' M.link.support = M.link.support
        rw [tangentMap_id, image_id]))

/-- The identity cylinder is a unit on the left. -/
theorem cylinder_refl_comp (M : LinkedBordism S T) :
    ((cylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (isOrientationPreserving_id S.surface.orientation)).comp M).IsEquivalent M :=
  (cylinder_comp _ _ (preservesLagrangian_refl S) M).trans
    (isEquivalent_of_support_eq rfl (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
      (fun _ => .rfl) (fun _ => .rfl) (by
        show tangentMap (collarModel 2) (collarModel 2) id '' M.link.support = M.link.support
        rw [tangentMap_id, image_id]))

end Canon.LinkedBordism

end
