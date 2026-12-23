import Canon.Other.Proofs.Lemmas.Manifold.SumFactor
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Glued
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionShift

/-!
# Sphere cuts beside another cobordism

An exterior variation stays one beside a cobordism that it leaves alone, so a cut along a sphere
stays one beside any cobordism. Adapted collars stay adapted beside each other.

## Main results

* `Canon.DecoratedCobordism.IsExteriorVariation.disjointSum_left`;
* `Canon.DecoratedCobordism.IsSphereCut.disjointSum_left`;
* `Canon.DecoratedCobordism.HasAdaptedCollar.disjointSum`,
  `Canon.DecoratedCobordism.HasAdaptedInCollar.disjointSum`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

open Skein (RibbonPicture SpacePicture IsPositiveEmbedding)
open Canon.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Sum

variable {r : ℕ} [r.AtLeastTwo] {M M' N : Type} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N]
  [IsManifold (collarModel 2) ∞ M] [IsManifold (collarModel 2) ∞ M']
  [IsManifold (collarModel 2) ∞ N]

/-- The picture of two graphs side by side is that of the two. -/
lemma ofGraph_disjointSum
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) N)
    (T' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) M) :
    RibbonPicture.ofGraph (T.disjointSum T') =
      ((RibbonPicture.ofGraph T).map Sum.inl).union ((RibbonPicture.ofGraph T').map Sum.inr) :=
  EmbeddedRibbonGraph.ofGraph_eq_union_map (T.strandsAlong_disjointSum T')
    (T.couponsAlong_disjointSum T')

variable {e : M' → M} {q : M'}

omit [IsManifold (collarModel 2) ∞ M] [IsManifold (collarModel 2) ∞ M']
  [IsManifold (collarModel 2) ∞ N] in
/-- A local diffeomorphism beside the identity is one at the points of its part. -/
lemma isLocalDiffeomorphAt_idSum_inr
    (h : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ e q) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (Sum.map (id : N → N) e) (Sum.inr q) :=
  IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_inr q)
    (h.comp (K := collarModel 2) (P := N ⊕ M) (isLocalDiffeomorph_inr (e q)))

omit [IsManifold (collarModel 2) ∞ M] [IsManifold (collarModel 2) ∞ M']
  [IsManifold (collarModel 2) ∞ N] in
/-- Any map beside the identity is a local diffeomorphism at the points of the other part. -/
lemma isLocalDiffeomorphAt_idSum_inl (e : M' → M) (y : N) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (Sum.map (id : N → N) e) (Sum.inl y) :=
  IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_inl y)
    (isLocalDiffeomorph_inl (M' := M) y)

/-- A positive map beside the identity is positive. -/
lemma preservesOrientationAt_idSum {o : ManifoldOrientation (collarModel 2) N}
    {o₁ : ManifoldOrientation (collarModel 2) M} {o₁' : ManifoldOrientation (collarModel 2) M'}
    {B : Set M'} (hd : ∀ p ∉ B, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ e p)
    (h : ∀ p ∉ B, PreservesOrientationAt o₁' o₁ e p) :
    ∀ p ∉ Sum.inr '' B, PreservesOrientationAt (o.sum o₁') (o.sum o₁) (Sum.map id e) p
  | Sum.inl y, _ => PreservesOrientationAt.of_comp_right (o.isOrientationPreserving_inl o₁' y)
      (o.isOrientationPreserving_inl o₁ y)
      ((isLocalDiffeomorphAt_idSum_inl e y).mdifferentiableAt (by simp)) (mdifferentiableAt_inl y)
  | Sum.inr q, hq => by
    have hq' : q ∉ B := fun h ↦ hq ⟨q, h, rfl⟩
    exact PreservesOrientationAt.of_comp_right (o.isOrientationPreserving_inr o₁' q)
      (PreservesOrientationAt.comp (f := e) (g := @Sum.inr N M)
        (o.isOrientationPreserving_inr o₁ (e q)) (h q hq') (mdifferentiableAt_inr _)
        ((hd q hq').mdifferentiableAt (by simp)))
      ((isLocalDiffeomorphAt_idSum_inr (hd q hq')).mdifferentiableAt (by simp))
      (mdifferentiableAt_inr q)

/-- A positive embedding of space into one part is one into the union. -/
lemma isPositiveEmbedding_inr (o : ManifoldOrientation (collarModel 2) N)
    {o₁ : ManifoldOrientation (collarModel 2) M} {φ : E3 → M}
    (h : IsPositiveEmbedding o₁ φ) : IsPositiveEmbedding (o.sum o₁) (Sum.inr ∘ φ) := by
  obtain ⟨hopen, hsm, hrank, hframe⟩ := h
  refine ⟨Topology.IsOpenEmbedding.inr.comp hopen, ContMDiff.inr.comp hsm, hrank, fun p ↦ ?_⟩
  simp only [show differential (𝓡 3) (collarModel 2) (Sum.inr ∘ φ : E3 → N ⊕ M) p =
      (differential (collarModel 2) (collarModel 2) (@Sum.inr N M) (φ p)).comp
        (differential (𝓡 3) (collarModel 2) φ p) from
      mfderiv_comp p (mdifferentiableAt_inr _) (hsm.mdifferentiable (by simp) p), differential_inr,
    ContinuousLinearMap.id_comp]
  exact hframe p

end Sum

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {A A' S T : DecoratedSurface r}

/-- A comparison of two classes off a set stays one beside a cobordism that is left alone. -/
lemma exists_class_disjointSum (B : DecoratedCobordism A A') {M M' : DecoratedCobordism S T}
    {e : M'.Carrier → M.Carrier} {K : Set M'.Carrier}
    (h : ∃ (f : C(↥(M'.graph.image ∪ K)ᶜ, M.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' M'.basePoints) (Subtype.val ⁻¹' M.basePoints))
      (j : C(↥(M'.graph.image ∪ K)ᶜ, M'.Complement))
      (hj : MapsTo j (Subtype.val ⁻¹' M'.basePoints) (Subtype.val ⁻¹' M'.basePoints)),
      (∀ p, (f p : M.Carrier) = e p.1) ∧ (∀ p, (j p : M'.Carrier) = p.1) ∧
        RelativeCohomologyOne.map f hf M.omega = RelativeCohomologyOne.map j hj M'.omega) :
    ∃ (f : C(↥((B.disjointSum M').graph.image ∪ Sum.inr '' K)ᶜ, (B.disjointSum M).Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' (B.disjointSum M').basePoints)
        (Subtype.val ⁻¹' (B.disjointSum M).basePoints))
      (j : C(↥((B.disjointSum M').graph.image ∪ Sum.inr '' K)ᶜ, (B.disjointSum M').Complement))
      (hj : MapsTo j (Subtype.val ⁻¹' (B.disjointSum M').basePoints)
        (Subtype.val ⁻¹' (B.disjointSum M').basePoints)),
      (∀ p, (f p : (B.disjointSum M).Carrier) = Sum.map id e p.1) ∧
        (∀ p, (j p : (B.disjointSum M').Carrier) = p.1) ∧
        RelativeCohomologyOne.map f hf (B.disjointSum M).omega =
          RelativeCohomologyOne.map j hj (B.disjointSum M').omega := by
  obtain ⟨f, hf, j, hj, hfe, hje, hω⟩ := h
  let G := ((B.disjointSum M').graph.image ∪ Sum.inr '' K)ᶜ
  have himg : ∀ p, p ∈ (B.disjointSum M').graph.image ↔
      Sum.elim (· ∈ B.graph.image) (· ∈ M'.graph.image) p := fun p ↦ by
    rw [show (B.disjointSum M').graph.image = _ from B.graph.image_disjointSum M'.graph]
    rcases p with y | q
    · exact ⟨fun h ↦ h.elim (fun ⟨_, hy, he⟩ ↦ Sum.inl_injective he ▸ hy)
        fun ⟨_, _, he⟩ ↦ absurd he Sum.inr_ne_inl, fun h ↦ Or.inl ⟨y, h, rfl⟩⟩
    · exact ⟨fun h ↦ h.elim (fun ⟨_, _, he⟩ ↦ absurd he Sum.inl_ne_inr)
        fun ⟨_, hq, he⟩ ↦ Sum.inr_injective he ▸ hq, fun h ↦ Or.inr ⟨q, h, rfl⟩⟩
  have hi₁ : ∀ y : B.Complement,
      (Sum.inl ∘ Subtype.val : B.Complement → B.Carrier ⊕ M'.Carrier) y ∈ G := by
    rintro y (hy | ⟨_, _, he⟩)
    exacts [y.2 ((himg (Sum.inl y.1)).1 hy), Sum.inr_ne_inl he]
  have hi₂ : ∀ q : ↥(M'.graph.image ∪ K)ᶜ,
      (Sum.inr ∘ Subtype.val : ↥(M'.graph.image ∪ K)ᶜ → B.Carrier ⊕ M'.Carrier) q ∈ G := by
    rintro q (hq | ⟨_, hq, he⟩)
    exacts [q.2 (Or.inl ((himg (Sum.inr q.1)).1 hq)),
      q.2 (Or.inr (Sum.inr_injective he ▸ hq))]
  let i₁ : C(B.Complement, ↥G) :=
    ⟨fun y ↦ ⟨_, hi₁ y⟩, (continuous_inl.comp continuous_subtype_val).subtype_mk hi₁⟩
  let i₂ : C(↥(M'.graph.image ∪ K)ᶜ, ↥G) :=
    ⟨fun q ↦ ⟨_, hi₂ q⟩, (continuous_inr.comp continuous_subtype_val).subtype_mk hi₂⟩
  let I : C(↥G, (B.disjointSum M').Complement) :=
    ⟨fun p ↦ ⟨p.1, fun hp ↦ p.2 (Or.inl hp)⟩, continuous_subtype_val.subtype_mk _⟩
  let split : ↥G → B.Complement ⊕ ↥(M'.graph.image ∪ K)ᶜ := fun p ↦
    match p with
    | ⟨Sum.inl y, hy⟩ => Sum.inl ⟨y, fun hy' ↦ hy (Or.inl ((himg (Sum.inl y)).2 hy'))⟩
    | ⟨Sum.inr q, hq⟩ => Sum.inr ⟨q, fun hq' ↦ hq (hq'.imp (himg (Sum.inr q)).2
        fun hK ↦ ⟨q, hK, rfl⟩)⟩
  have hsplit : Continuous split := continuous_def.2 fun U hU ↦ by
    obtain ⟨V, hV, hV₁⟩ := isOpen_induced_iff.1 (isOpen_sum_iff.1 hU).1
    obtain ⟨V', hV', hV₂⟩ := isOpen_induced_iff.1 (isOpen_sum_iff.1 hU).2
    refine isOpen_induced_iff.2 ⟨Sum.inl '' V ∪ Sum.inr '' V',
      (isOpenMap_inl V hV).union (isOpenMap_inr V' hV'), Set.ext ?_⟩
    rintro ⟨y | q, h⟩
    · refine Iff.trans ?_ (Set.ext_iff.1 hV₁ ⟨y, fun hy ↦ h (Or.inl ((himg (Sum.inl y)).2 hy))⟩)
      exact ⟨fun h ↦ h.elim (fun ⟨_, hy, he⟩ ↦ Sum.inl_injective he ▸ hy)
        fun ⟨_, _, he⟩ ↦ absurd he Sum.inr_ne_inl, fun h ↦ Or.inl ⟨y, h, rfl⟩⟩
    · refine Iff.trans ?_ (Set.ext_iff.1 hV₂ ⟨q, fun hq ↦ h (hq.imp (himg (Sum.inr q)).2
        fun hK ↦ ⟨q, hK, rfl⟩)⟩)
      exact ⟨fun h ↦ h.elim (fun ⟨_, _, he⟩ ↦ absurd he Sum.inl_ne_inr)
        fun ⟨_, hq, he⟩ ↦ Sum.inr_injective he ▸ hq, fun h ↦ Or.inr ⟨q, h, rfl⟩⟩
  let F : C(↥G, (B.disjointSum M).Complement) :=
    ⟨fun p ↦ Sum.elim (B.complementInl M) (B.complementInr M ∘ f) (split p),
      ((B.complementInl M).continuous.sumElim
        ((B.complementInr M).continuous.comp f.continuous)).comp hsplit⟩
  have hF : MapsTo F (Subtype.val ⁻¹' (B.disjointSum M').basePoints)
      (Subtype.val ⁻¹' (B.disjointSum M).basePoints) := by
    rintro ⟨y | q, hp⟩ hb
    · exact (B.inl_mem_sumBase M).2 ((B.inl_mem_sumBase M').1 hb)
    · exact (B.inr_mem_sumBase M).2 (hf ((B.inr_mem_sumBase M').1 hb))
  refine ⟨F, hF, I, fun _ hb ↦ hb, ?_, fun _ ↦ rfl, RelativeCohomologyOne.eq_of_restrict_parts
    i₁ (s := Subtype.val ⁻¹' B.basePoints) (fun y hy ↦ (B.inl_mem_sumBase M').2 hy)
    i₂ (t := Subtype.val ⁻¹' M'.basePoints) (fun q hq ↦ (B.inr_mem_sumBase M').2 hq)
    ⟨split, hsplit⟩ ?_ ?_ ?_ ?_⟩
  · rintro ⟨y | q, hp⟩
    exacts [rfl, congrArg Sum.inr (hfe _)]
  · rintro ⟨y | q, hp⟩ hb
    exacts [(B.inl_mem_sumBase M').1 hb, (B.inr_mem_sumBase M').1 hb]
  · rintro ⟨y | q, hp⟩ <;> rfl
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    exact ((RelativeCohomologyOne.map_congr (g := B.complementInl M) rfl _ _ _).trans
      (B.map_complementInl_sumClass M)).trans
        (((RelativeCohomologyOne.map_congr (g := B.complementInl M') rfl _ _ _).trans
          (B.map_complementInl_sumClass M')).symm)
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    refine ((RelativeCohomologyOne.map_congr (g := (B.complementInr M).comp f) rfl _ _ _).trans
      ((RelativeCohomologyOne.map_map f hf (B.complementInr M) _ _).symm.trans
        (congrArg _ (B.map_complementInr_sumClass M)))).trans ?_
    refine hω.trans (((congrArg _ (B.map_complementInr_sumClass M')).symm.trans
      (RelativeCohomologyOne.map_map j hj (B.complementInr M') _ _)).trans ?_)
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun q ↦ Subtype.ext
      (congrArg Sum.inr (hje q))) _ _ _

namespace IsExteriorVariation

variable {M M' : DecoratedCobordism S T} {e : M'.Carrier → M.Carrier} {K : Set M'.Carrier}

/-- An exterior variation stays one beside a cobordism that it leaves alone. -/
theorem disjointSum_left (h : IsExteriorVariation M M' e K) (B : DecoratedCobordism A A') :
    IsExteriorVariation (B.disjointSum M) (B.disjointSum M') (Sum.map id e) (Sum.inr '' K) := by
  have hd : ∀ p ∉ Sum.inr '' K, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
      (Sum.map (id : B.Carrier → B.Carrier) e) p
    | Sum.inl y, _ => isLocalDiffeomorphAt_idSum_inl e y
    | Sum.inr q, hq => isLocalDiffeomorphAt_idSum_inr
        (h.isLocalDiffeomorphAt q fun hq' ↦ hq ⟨q, hq', rfl⟩)
  refine ⟨(Topology.IsClosedEmbedding.inr.isClosedMap _ h.isClosed), ?_, ?_, ?_, hd,
    preservesOrientationAt_idSum h.isLocalDiffeomorphAt h.positive, ?_, ?_, ?_⟩
  · show B.weight + M'.weight = B.weight + M.weight
    rw [h.weight]
  · ext p
    refine (Bordism.boundaryRelation_sum B.bordism M'.bordism p).trans (Iff.trans ?_
      (Bordism.boundaryRelation_sum B.bordism M.bordism p).symm)
    rw [h.boundaryRelation]
  · obtain ⟨ε, hε, hi, ho⟩ := h.exists_collar
    refine ⟨ε, hε, ?_, ?_⟩
    · rintro ⟨y | y, z⟩ hz
      · exact ⟨fun ⟨_, _, he⟩ ↦ Sum.inr_ne_inl he, rfl⟩
      · exact ⟨fun ⟨q, hq, he⟩ ↦ (hi (y, z) hz).1 (Sum.inr_injective he ▸ hq),
          congrArg Sum.inr (hi (y, z) hz).2⟩
    · rintro ⟨y | y, z⟩ hz
      · exact ⟨fun ⟨_, _, he⟩ ↦ Sum.inr_ne_inl he, rfl⟩
      · exact ⟨fun ⟨q, hq, he⟩ ↦ (ho (y, z) hz).1 (Sum.inr_injective he ▸ hq),
          congrArg Sum.inr (ho (y, z) hz).2⟩
  · refine eq_univ_of_forall ?_
    rintro (y | x)
    · exact ⟨Sum.inl y, fun ⟨_, _, he⟩ ↦ Sum.inr_ne_inl he, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := h.image_compl.ge (mem_univ x)
      exact ⟨Sum.inr q, fun ⟨_, hq', he⟩ ↦ hq (Sum.inr_injective he ▸ hq'), rfl⟩
  · have hl : (Sum.inl : B.Carrier → B.Carrier ⊕ M'.Carrier) ⁻¹' (Sum.inr '' K)ᶜ = univ :=
      eq_univ_of_forall fun y ⟨_, _, he⟩ ↦ Sum.inr_ne_inl he
    have hr : (Sum.inr : M'.Carrier → B.Carrier ⊕ M'.Carrier) ⁻¹' (Sum.inr '' K)ᶜ = Kᶜ := by
      rw [preimage_compl, preimage_image_eq _ Sum.inr_injective]
    show ((RibbonPicture.ofGraph (B.graph.disjointSum M'.graph)).restrict (Sum.inr '' K)ᶜ).map _ =
      RibbonPicture.ofGraph (B.graph.disjointSum M.graph)
    rw [ofGraph_disjointSum, ofGraph_disjointSum, RibbonPicture.restrict_union,
      RibbonPicture.restrict_map, RibbonPicture.restrict_map, hl, hr, RibbonPicture.map_union,
      RibbonPicture.restrict_eq_self (subset_univ _)]
    refine congrArg₂ RibbonPicture.union ?_ ?_
    · exact map_map_at (RibbonPicture.proj_direction_ofGraph _) (fun _ _ ↦ mdifferentiableAt_inl _)
        fun _ _ ↦ (isLocalDiffeomorphAt_idSum_inl e _).mdifferentiableAt (by simp)
    · rw [map_map_at (P := (RibbonPicture.ofGraph M'.graph).restrict Kᶜ)
          (fun d hd ↦ RibbonPicture.proj_direction_ofGraph _ d hd.1)
          (fun _ _ ↦ mdifferentiableAt_inr _) (fun d hd ↦
            (isLocalDiffeomorphAt_idSum_inr (h.isLocalDiffeomorphAt _ hd.2)).mdifferentiableAt
              (by simp)),
        show Sum.map id e ∘ Sum.inr = (Sum.inr ∘ e : M'.Carrier → B.Carrier ⊕ M.Carrier) from rfl,
        ← map_map_at (P := (RibbonPicture.ofGraph M'.graph).restrict Kᶜ)
          (fun d hd ↦ RibbonPicture.proj_direction_ofGraph _ d hd.1)
          (fun d hd ↦ (h.isLocalDiffeomorphAt _ hd.2).mdifferentiableAt (by simp))
          (fun _ _ ↦ mdifferentiableAt_inr _), h.picture]
  exact B.exists_class_disjointSum h.exists_class

end IsExteriorVariation

/-- A cut along a sphere stays one beside a cobordism that it leaves alone. -/
theorem IsSphereCut.disjointSum_left {M M' : DecoratedCobordism S T} {φ₁ φ₂ : E3 → M'.Carrier}
    {e : M'.Carrier → M.Carrier} {t : List (TangleEnd (UnrolledWeightModule r))}
    {x : Fin t.length → ℝ}
    {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂) (B : DecoratedCobordism A A') :
    IsSphereCut (B.disjointSum M) (B.disjointSum M') (Sum.inr ∘ φ₁) (Sum.inr ∘ φ₂) (Sum.map id e)
      t x P₁ P₂ := by
  have hU : Sum.inr ∘ φ₁ '' closedBall 0 1 ∪ Sum.inr ∘ φ₂ '' closedBall 0 1 =
      (Sum.inr '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) :
        Set (B.Carrier ⊕ M'.Carrier)) := by
    rw [image_union, image_comp, image_comp]
  have hball : ∀ {φ : E3 → M'.Carrier}, IsPositiveEmbedding M'.bordism.orientation φ →
      ∀ {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))},
        (RibbonPicture.ofGraph M'.graph).restrict (φ '' closedBall 0 4) =
          (P.map φ : RibbonPicture _ _ (collarModel 2) M'.Carrier) →
        (RibbonPicture.ofGraph (B.graph.disjointSum M'.graph)).restrict
            (Sum.inr ∘ φ '' closedBall 0 4) =
          (P.map (Sum.inr ∘ φ) : RibbonPicture _ _ (collarModel 2) (B.Carrier ⊕ M'.Carrier)) := by
    intro φ hφ P hP
    rw [ofGraph_disjointSum, RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty
        (P := (RibbonPicture.ofGraph B.graph).map Sum.inl), (RibbonPicture.union_empty _).2,
      RibbonPicture.restrict_map, image_comp, preimage_image_eq _ Sum.inr_injective, hP,
      RibbonPicture.map_map _ (hφ.2.1.mdifferentiable (by simp))
        (fun x ↦ mdifferentiableAt_inr x)]
    rw [RibbonPicture.points_map, disjoint_left]
    rintro _ ⟨y, -, rfl⟩ ⟨v, -, he⟩
    exact Sum.inr_ne_inl he
  refine ⟨?_, isPositiveEmbedding_inr B.bordism.orientation h.chart₁,
    isPositiveEmbedding_inr B.bordism.orientation h.chart₂, ?_, h.cap, h.center_mem, h.star,
    hball h.chart₁ h.ball₁, hball h.chart₂ h.ball₂,
    fun v hv ↦ congrArg Sum.inr (h.turn v hv), ?_⟩
  · exact hU ▸ h.exterior.disjointSum_left B
  · exact (disjoint_image_of_injective Sum.inr_injective h.disjoint).mono (image_comp _ _ _).le
      (image_comp _ _ _).le
  · rintro (y | p) hp (y' | q) hq he
    · exact Or.inl (congrArg Sum.inl (Sum.inl_injective he :))
    · exact absurd he Sum.inl_ne_inr
    · exact absurd he Sum.inr_ne_inl
    · rcases h.eq_iff p (fun hp' ↦ hp (hU.ge ⟨p, hp', rfl⟩)) q
          (fun hq' ↦ hq (hU.ge ⟨q, hq', rfl⟩)) (Sum.inr_injective he) with
        rfl | ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [Or.inl rfl, Or.inr ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩]

end DecoratedCobordism

section Collar

variable {Y Y' : ClosedOrientedManifold 2} {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W']
  [IsManifold (collarModel 2) ∞ W] [IsManifold (collarModel 2) ∞ W']
  {c : Y.Collar → W} {c' : Y'.Collar → W'}

omit [IsManifold (collarModel 2) ∞ W] [IsManifold (collarModel 2) ∞ W'] in
/-- The differential of two collars side by side over the first part. -/
lemma differential_sumProdMap_inl (hc : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c)
    (hc' : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c') (y : Y.carrier)
    (z : EuclideanHalfSpace 1) :
    differential (collarModel 2) (collarModel 2) (sumProdMap c c')
      ((Sum.inl y : Y.carrier ⊕ Y'.carrier), z) =
      differential (collarModel 2) (collarModel 2) c (y, z) := by
  let ι : Y.carrier × EuclideanHalfSpace 1 →
      (Y.carrier ⊕ Y'.carrier) × EuclideanHalfSpace 1 := Prod.map Sum.inl id
  have hι : MDifferentiableAt (collarModel 2) (collarModel 2) ι (y, z) :=
    (mdifferentiableAt_inl y).prodMap mdifferentiableAt_id
  have h₁ : differential (collarModel 2) (collarModel 2) ι (y, z) = ContinuousLinearMap.id ℝ _ := by
    refine (mfderiv_prodMap (p := (y, z)) (mdifferentiableAt_inl y) mdifferentiableAt_id).trans ?_
    show (differential (𝓡 2) (𝓡 2) (@Sum.inl Y.carrier Y'.carrier) y).prodMap
      (differential (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) z) = _
    rw [differential_inl, show differential (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) z =
      ContinuousLinearMap.id ℝ _ from mfderiv_id]
    rfl
  have h₂ : differential (collarModel 2) (collarModel 2) (sumProdMap c c' ∘ ι) (y, z) =
      differential (collarModel 2) (collarModel 2) (sumProdMap c c') (Sum.inl y, z) := by
    rw [show differential (collarModel 2) (collarModel 2) (sumProdMap c c' ∘ ι) (y, z) =
        (differential (collarModel 2) (collarModel 2) (sumProdMap c c') (ι (y, z))).comp
          (differential (collarModel 2) (collarModel 2) ι (y, z)) from
        mfderiv_comp _ ((isLocalDiffeomorph_sumProdMap hc hc').mdifferentiable (by simp) _) hι,
      h₁, ContinuousLinearMap.comp_id]
    rfl
  rw [← h₂, show sumProdMap c c' ∘ ι = (Sum.inl ∘ c : _ → W ⊕ W') from rfl,
    show differential (collarModel 2) (collarModel 2) (Sum.inl ∘ c : _ → W ⊕ W') (y, z) =
      (differential (collarModel 2) (collarModel 2) (@Sum.inl W W') (c (y, z))).comp
        (differential (collarModel 2) (collarModel 2) c (y, z)) from
      mfderiv_comp _ (mdifferentiableAt_inl _) (hc.mdifferentiable (by simp) _),
    differential_inl, ContinuousLinearMap.id_comp]

omit [IsManifold (collarModel 2) ∞ W] [IsManifold (collarModel 2) ∞ W'] in
/-- The differential of two collars side by side over the second part. -/
lemma differential_sumProdMap_inr (hc : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c)
    (hc' : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c') (y : Y'.carrier)
    (z : EuclideanHalfSpace 1) :
    differential (collarModel 2) (collarModel 2) (sumProdMap c c')
      ((Sum.inr y : Y.carrier ⊕ Y'.carrier), z) =
      differential (collarModel 2) (collarModel 2) c' (y, z) := by
  let ι : Y'.carrier × EuclideanHalfSpace 1 →
      (Y.carrier ⊕ Y'.carrier) × EuclideanHalfSpace 1 := Prod.map Sum.inr id
  have hι : MDifferentiableAt (collarModel 2) (collarModel 2) ι (y, z) :=
    (mdifferentiableAt_inr y).prodMap mdifferentiableAt_id
  have h₁ : differential (collarModel 2) (collarModel 2) ι (y, z) = ContinuousLinearMap.id ℝ _ := by
    refine (mfderiv_prodMap (p := (y, z)) (mdifferentiableAt_inr y) mdifferentiableAt_id).trans ?_
    show (differential (𝓡 2) (𝓡 2) (@Sum.inr Y.carrier Y'.carrier) y).prodMap
      (differential (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) z) = _
    rw [differential_inr, show differential (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) z =
      ContinuousLinearMap.id ℝ _ from mfderiv_id]
    rfl
  have h₂ : differential (collarModel 2) (collarModel 2) (sumProdMap c c' ∘ ι) (y, z) =
      differential (collarModel 2) (collarModel 2) (sumProdMap c c') (Sum.inr y, z) := by
    rw [show differential (collarModel 2) (collarModel 2) (sumProdMap c c' ∘ ι) (y, z) =
        (differential (collarModel 2) (collarModel 2) (sumProdMap c c') (ι (y, z))).comp
          (differential (collarModel 2) (collarModel 2) ι (y, z)) from
        mfderiv_comp _ ((isLocalDiffeomorph_sumProdMap hc hc').mdifferentiable (by simp) _) hι,
      h₁, ContinuousLinearMap.comp_id]
    rfl
  rw [← h₂, show sumProdMap c c' ∘ ι = (Sum.inr ∘ c' : _ → W ⊕ W') from rfl,
    show differential (collarModel 2) (collarModel 2) (Sum.inr ∘ c' : _ → W ⊕ W') (y, z) =
      (differential (collarModel 2) (collarModel 2) (@Sum.inr W W') (c' (y, z))).comp
        (differential (collarModel 2) (collarModel 2) c' (y, z)) from
      mfderiv_comp _ (mdifferentiableAt_inr _) (hc'.mdifferentiable (by simp) _),
    differential_inr, ContinuousLinearMap.id_comp]

end Collar

namespace Bordism

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y X' Y' : ClosedOrientedManifold 2} {B : Bordism X Y} {B' : Bordism X' Y'}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier}
  {G' : EmbeddedRibbonGraph κ Coupon (collarModel 2) B'.carrier}
  {P : EndPoints κ Y} {P' : EndPoints κ Y'} {P'' : EndPoints κ (Y.disjointUnion Y')}

/-- Collars adapted to two graphs are adapted to the two side by side. -/
theorem HasAdaptedEnds.sum (h : B.HasAdaptedEnds G P) (h' : B'.HasAdaptedEnds G' P')
    (σ : Fin P.num ⊕ Fin P'.num ≃ Fin P''.num)
    (hp : ∀ j, P''.point (σ j) = Sum.map P.point P'.point j)
    (hv : ∀ j, P''.vector (σ j) = Sum.elim P.vector P'.vector j)
    (hs : ∀ j, P''.starts (σ j) = Sum.elim P.starts P'.starts j)
    (hk : ∀ j, P''.colour (σ j) = Sum.elim P.colour P'.colour j) :
    (B.sum B').HasAdaptedEnds (G.disjointSum G') P'' := by
  have hl : ∀ {x : B.carrier}, (Sum.inl x : B.carrier ⊕ B'.carrier) ∈
      range (sumProdMap B.outCollar B'.outCollar) → x ∈ range B.outCollar := by
    rintro x ⟨⟨y | y, z⟩, he⟩
    exacts [⟨(y, z), Sum.inl_injective he⟩, absurd he Sum.inr_ne_inl]
  have hr : ∀ {x : B'.carrier}, (Sum.inr x : B.carrier ⊕ B'.carrier) ∈
      range (sumProdMap B.outCollar B'.outCollar) → x ∈ range B'.outCollar := by
    rintro x ⟨⟨y | y, z⟩, he⟩
    exacts [absurd he Sum.inl_ne_inr, ⟨(y, z), Sum.inr_injective he⟩]
  have hdl := differential_sumProdMap_inl B.isLocalDiffeomorph_outCollar
    B'.isLocalDiffeomorph_outCollar
  have hdr := differential_sumProdMap_inr B.isLocalDiffeomorph_outCollar
    B'.isLocalDiffeomorph_outCollar
  -- the fields on the plain disjoint union
  have h₁ : ∀ k z, sumProdMap B.outCollar B'.outCollar (Sum.map P.point P'.point k, z) ∈
      (G.disjointSum G').image := by
    intro k z
    rw [G.image_disjointSum]
    rcases k with j | j
    exacts [Or.inl ⟨_, h.line_mem j z, rfl⟩, Or.inr ⟨_, h'.line_mem j z, rfl⟩]
  have h₂ : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      (G.disjointSum G').coupon k p ∉ range (sumProdMap B.outCollar B'.outCollar) := by
    intro k p hp'
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
    show Sum.elim G.mapInl.coupon G'.mapInr.coupon (finSumFinEquiv.symm (finSumFinEquiv k)) p ∉ _
    rw [Equiv.symm_apply_apply]
    rcases k with k | k
    exacts [fun hm ↦ h.coupon_notMem k p hp' (hl hm), fun hm ↦ h'.coupon_notMem k p hp' (hr hm)]
  have h₃ : ∀ l t, (G.disjointSum G').curve (Sum.inl l) t ∉
      range (sumProdMap B.outCollar B'.outCollar) := by
    intro l t hm
    obtain ⟨l | l, rfl⟩ := finSumFinEquiv.surjective l
    · have hb : (G.disjointSum G').band (Sum.inl (finSumFinEquiv (Sum.inl l))) =
          G.mapInl.band (Sum.inl l) := Fin.append_left _ _ l
      rw [G.curve_of_band G' hb] at hm
      exact h.loop_notMem l t (hl hm)
    · have hb : (G.disjointSum G').band (Sum.inl (finSumFinEquiv (Sum.inr l))) =
          G'.mapInr.band (Sum.inl l) := Fin.append_right _ _ l
      rw [G.curve_of_band_inr G' hb] at hm
      exact h'.loop_notMem l t (hr hm)
  have h₄ : ∀ e, ∀ t ∈ (G.disjointSum G').domain e,
      (G.disjointSum G').curve e t ∈ range (sumProdMap B.outCollar B'.outCollar) →
      ∃ k z, ∃ w : EuclideanSpace ℝ (Fin 1),
        (G.disjointSum G').curve e t =
          sumProdMap B.outCollar B'.outCollar (Sum.map P.point P'.point k, z) ∧
        (G.disjointSum G').strandColour e = Sum.elim P.colour P'.colour k ∧
        (G.disjointSum G').velocity e t =
          differential (collarModel 2) (collarModel 2) (sumProdMap B.outCollar B'.outCollar)
            (Sum.map P.point P'.point k, z) ((0 : EuclideanSpace ℝ (Fin 2)), w) ∧
        0 < (if Sum.elim P.starts P'.starts k then (1 : ℝ) else -1) * w 0 := by
    intro e t ht hm
    rcases G.strand_cases G' e with ⟨e₁, -, hb, hd, hc⟩ | ⟨e₂, -, hb, hd, hc⟩
    · rw [G.curve_of_band G' hb] at hm ⊢
      obtain ⟨j, z, w, he, hcol, hvel, hw⟩ := h.strand e₁ t (hd ▸ ht) (hl hm)
      refine ⟨Sum.inl j, z, w, congrArg Sum.inl he, hc.trans hcol, ?_, hw⟩
      rw [G.velocity_of_band G' hb hd (hd ▸ ht),
        mfderiv_sumInl (q := G.curve e₁ t) (p := Sum.inl (G.curve e₁ t))]
      exact hvel.trans (DFunLike.congr_fun (hdl _ z) _).symm
    · rw [G.curve_of_band_inr G' hb] at hm ⊢
      obtain ⟨j, z, w, he, hcol, hvel, hw⟩ := h'.strand e₂ t (hd ▸ ht) (hr hm)
      refine ⟨Sum.inr j, z, w, congrArg Sum.inr he, hc.trans hcol, ?_, hw⟩
      rw [G.velocity_of_band_inr G' hb hd (hd ▸ ht), mfderiv_sumInr (q' := G'.curve e₂ t)]
      exact hvel.trans (DFunLike.congr_fun (hdr _ z) _).symm
  have h₅ : ∀ e, ∀ t ∈ (G.disjointSum G').domain e, ∀ k z,
      (G.disjointSum G').curve e t =
        sumProdMap B.outCollar B'.outCollar (Sum.map P.point P'.point k, z) →
      (((G.disjointSum G').band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (collarModel 2) (collarModel 2) (sumProdMap B.outCollar B'.outCollar)
          (Sum.map P.point P'.point k, z) (Sum.elim P.vector P'.vector k, 0) := by
    intro e t ht k z he
    rcases G.strand_cases G' e with ⟨e₁, -, hb, hd, -⟩ | ⟨e₂, -, hb, hd, -⟩
    · rw [G.curve_of_band G' hb] at he
      rcases k with j | j
      · have hf := h.framing e₁ t (hd ▸ ht) j z (Sum.inl_injective he)
        rw [(congrFun hb t).trans (G.band_map _ _ _ e₁ t)]
        show mfderiv (collarModel 2) (collarModel 2) (@Sum.inl B.carrier B'.carrier)
          (G.band e₁ t).proj (G.band e₁ t).2 = _
        rw [mfderiv_sumInl (q := (G.band e₁ t).proj) (p := Sum.inl (G.band e₁ t).proj)]
        exact hf.trans (DFunLike.congr_fun (hdl _ z) _).symm
      · exact absurd he Sum.inl_ne_inr
    · rw [G.curve_of_band_inr G' hb] at he
      rcases k with j | j
      · exact absurd he Sum.inr_ne_inl
      · have hf := h'.framing e₂ t (hd ▸ ht) j z (Sum.inr_injective he)
        rw [(congrFun hb t).trans (G'.band_map _ _ _ e₂ t)]
        show mfderiv (collarModel 2) (collarModel 2) (@Sum.inr B.carrier B'.carrier)
          (G'.band e₂ t).proj (G'.band e₂ t).2 = _
        rw [mfderiv_sumInr (q' := (G'.band e₂ t).proj)]
        exact hf.trans (DFunLike.congr_fun (hdr _ z) _).symm
  refine ⟨⟨(B.sum B').isOpenEmbedding_outCollar, (B.sum B').isLocalDiffeomorph_outCollar,
    (B.sum B').isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl, ?_, h₂, h₃, ?_⟩, ?_⟩
  · intro j z
    obtain ⟨j, rfl⟩ := σ.surjective j
    rw [hp]
    exact h₁ j z
  · intro e t ht hm
    obtain ⟨k, z, w, he, hcol, hvel, hw⟩ := h₄ e t ht hm
    refine ⟨σ k, z, w, ?_, hcol.trans (hk k).symm, ?_, by rwa [hs]⟩
    · rw [hp]; exact he
    · rw [hp]; exact hvel
  · intro e t ht j z he
    obtain ⟨j, rfl⟩ := σ.surjective j
    rw [hp] at he ⊢
    rw [hv]
    exact h₅ e t ht j z he

end Bordism

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T S' T' : DecoratedSurface r} {M : DecoratedCobordism S T}
  {N : DecoratedCobordism S' T'}

/-- A marked point of two surfaces side by side, with its framing vector. -/
lemma strandVector_disjointUnion (j : Fin S.numPoints ⊕ Fin S'.numPoints) :
    (S.disjointUnion S').strandVector (finSumFinEquiv j) =
      Sum.elim S.strandVector S'.strandVector j := by
  show (if Sum.elim S.sign S'.sign (finSumFinEquiv.symm (finSumFinEquiv j)) then (1 : ℝ) else -1) •
    ((S.sumPoint S' (finSumFinEquiv j)).2 : EuclideanSpace ℝ (Fin 2)) = _
  unfold DecoratedSurface.sumPoint
  rw [Equiv.symm_apply_apply]
  cases j <;> rfl

/-- Adapted outgoing collars are adapted side by side. -/
theorem HasAdaptedCollar.disjointSum (h : M.HasAdaptedCollar) (h' : N.HasAdaptedCollar) :
    (M.disjointSum N).HasAdaptedCollar :=
  Bordism.HasAdaptedEnds.sum h h' finSumFinEquiv
    (fun j ↦ (T.sumPoint_proj T' _).trans (congrArg (Sum.map _ _)
      (finSumFinEquiv.symm_apply_apply j)))
    strandVector_disjointUnion
    (fun j ↦ congrArg (Sum.elim T.sign T'.sign) (finSumFinEquiv.symm_apply_apply j))
    fun j ↦ congrArg (Sum.elim T.colour T'.colour) (finSumFinEquiv.symm_apply_apply j)

/-- Adapted incoming collars are adapted side by side. -/
theorem HasAdaptedInCollar.disjointSum (h : M.HasAdaptedInCollar) (h' : N.HasAdaptedInCollar) :
    (M.disjointSum N).HasAdaptedInCollar := by
  have hh := Bordism.HasAdaptedEnds.sum (P'' := (S.disjointUnion S').startPoints) h h'
    finSumFinEquiv
    (fun j ↦ (S.sumPoint_proj S' _).trans (congrArg (Sum.map _ _)
      (finSumFinEquiv.symm_apply_apply j)))
    strandVector_disjointUnion
    (fun j ↦ (congrArg (fun k ↦ !Sum.elim S.sign S'.sign k)
      (finSumFinEquiv.symm_apply_apply j)).trans (by cases j <;> rfl))
    fun j ↦ congrArg (Sum.elim S.colour S'.colour) (finSumFinEquiv.symm_apply_apply j)
  let R := (M.bordism.sum N.bordism).reverse
  exact ⟨⟨R.isOpenEmbedding_outCollar, R.isLocalDiffeomorph_outCollar,
    R.isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl, hh.line_mem, hh.coupon_notMem,
    hh.loop_notMem, hh.strand⟩, hh.framing⟩

end DecoratedCobordism

end Canon

end
