import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelSum

/-!
# Reparametrising the incoming surface of a decorated cobordism

A relabelling of decorated surfaces turns a cobordism out of the second into one out of the
first. Relabelling both sides of the surface along which two cobordisms are glued does not change
what is glued: the Maslov index is unchanged as the relabelling preserves the cup product.

## Main definitions

* `Canon.DecoratedCobordism.relabelIn`, `Canon.DecoratedSurface.Relabelling.cohomologyEquiv`.

## Main results

* `Canon.DecoratedCobordism.IsGluing.relabel_middle`;
* `Canon.DecoratedCobordism.IsComposite.relabel_left`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- An orientation-preserving diffeomorphism of surfaces preserves the cup product form. -/
theorem ClosedOrientedManifold.cupForm_map {X Y : ClosedOrientedManifold 2}
    (φ : X.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (u v : RealFirstCohomology X.carrier) :
    Y.cupForm (RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩ u)
      (RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩ v) = X.cupForm u v := by
  obtain ⟨u', rfl⟩ := Bordism.restrictIn_cylinder_surjective φ hφ u
  obtain ⟨v', rfl⟩ := Bordism.restrictIn_cylinder_surjective φ hφ v
  exact (congrArg₂ (fun a b ↦ Y.cupForm a b) (Bordism.restrictOut_cylinder φ hφ u').symm
    (Bordism.restrictOut_cylinder φ hφ v').symm).trans
      ((Bordism.cylinder φ hφ).cupForm_eq_of_extension u' v').symm

namespace Bordism

variable {X Y Z : ClosedOrientedManifold 2}

/-- Restriction to a reparametrised outgoing boundary. -/
theorem restrictOut_postcomp (W : Bordism X Y) (φ : Y.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Z.carrier)
    (hφ : IsOrientationPreserving Y.orientation Z.orientation φ) :
    (W.postcomp φ hφ).restrictOut =
      RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩ ∘ₗ W.restrictOut := by
  refine LinearMap.ext fun u ↦ AddMonoidHom.ext fun a ↦ ?_
  exact congrArg u (singularHomologyMap_comp
    ⟨fun y ↦ W.outCollar (y, 0), W.isOpenEmbedding_outCollar.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ ⟨φ.symm, φ.symm.continuous⟩ a)

/-- Restriction to a reparametrised incoming boundary. -/
theorem restrictIn_precomp (W : Bordism Y X) (φ : Z.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.carrier)
    (hφ : IsOrientationPreserving Z.orientation Y.orientation φ) :
    (W.precomp φ hφ).restrictIn = RealFirstCohomology.map ⟨φ, φ.continuous⟩ ∘ₗ W.restrictIn := by
  refine LinearMap.ext fun u ↦ AddMonoidHom.ext fun a ↦ ?_
  exact congrArg u (singularHomologyMap_comp
    ⟨fun x ↦ W.inCollar (x, 0), W.isOpenEmbedding_inCollar.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ ⟨φ, φ.continuous⟩ a)

end Bordism

namespace DecoratedSurface.Relabelling

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

/-- The pullback of first real cohomology along the inverse of a relabelling. -/
def cohomologyEquiv (L : Relabelling S T) :
    RealFirstCohomology S.surface.carrier ≃ₗ[ℝ] RealFirstCohomology T.surface.carrier :=
  LinearEquiv.ofLinearMap
    (RealFirstCohomology.map ⟨L.toDiffeomorph.symm, L.toDiffeomorph.symm.continuous⟩)
    (RealFirstCohomology.map ⟨L.toDiffeomorph, L.toDiffeomorph.continuous⟩)
    (LinearMap.ext (RealFirstCohomology.map_map_of_leftInverse _
      ⟨L.toDiffeomorph, L.toDiffeomorph.continuous⟩ L.toDiffeomorph.apply_symm_apply))
    (LinearMap.ext (RealFirstCohomology.map_map_of_leftInverse _
      ⟨L.toDiffeomorph.symm, L.toDiffeomorph.symm.continuous⟩ L.toDiffeomorph.symm_apply_apply))

lemma lagrangian_eq_map (L : Relabelling S T) :
    T.lagrangian = S.lagrangian.map L.cohomologyEquiv.toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm]
  exact L.lagrangian_eq

end DecoratedSurface.Relabelling

namespace DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R S T U : DecoratedSurface r}

lemma inBoundary_precomp (W : Bordism T.surface U.surface) (L : Relabelling S T) :
    (W.precomp L.toDiffeomorph L.preserves).inBoundary = W.inBoundary :=
  L.toDiffeomorph.surjective.range_comp fun x ↦ W.inCollar (x, 0)

lemma image_inFace_precomp (W : Bordism T.surface U.surface) (L : Relabelling S T)
    (s : Set S.surface.carrier) :
    (W.precomp L.toDiffeomorph L.preserves).inFace '' s = W.inFace '' (L.toDiffeomorph '' s) :=
  (image_image W.inFace _ s).symm

lemma precomp_basePoints (W : Bordism T.surface U.surface) (L : Relabelling S T) :
    (W.precomp L.toDiffeomorph L.preserves).inFace '' range S.basePoint ∪
        (W.precomp L.toDiffeomorph L.preserves).outFace '' range U.basePoint =
      W.inFace '' range T.basePoint ∪ W.outFace '' range U.basePoint := by
  rw [image_inFace_precomp, L.range_basePoint]
  rfl

/-- A decorated cobordism with its incoming surface reparametrised. -/
def relabelIn (M : DecoratedCobordism T U) (L : Relabelling S T) : DecoratedCobordism S U where
  bordism := M.bordism.precomp L.toDiffeomorph L.preserves
  weight := M.weight
  graph := M.graph
  endEquiv := M.endEquiv.trans (Equiv.sumCongr L.pointEquiv.symm (Equiv.refl _))
  isMarkedEnd i b e h := by
    have h0 := M.isMarkedEnd i b e h
    rw [Equiv.trans_apply]
    revert h0
    rcases M.endEquiv e with q | q
    swap
    · exact id
    obtain ⟨p, rfl⟩ := L.pointEquiv.surjective q
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, Equiv.symm_apply_apply, L.point_eq,
      L.sign_eq, L.colour_eq]
    rintro ⟨⟨hc, hp, hv, a, ha, he⟩, hs⟩
    have hd := mfderiv_comp (S.point p).proj
      ((M.bordism.contMDiff_inFace.mdifferentiable (by simp)) _)
      ((L.toDiffeomorph.mdifferentiable (by simp)) _)
    refine ⟨⟨hc, hp, ?_, a, ha, he.trans (congrArg (a • ·) ?_)⟩, hs⟩
    · rintro ⟨u, hu⟩
      exact hv ⟨differential (𝓡 2) (𝓡 2) L.toDiffeomorph (S.point p).proj u,
        (DFunLike.congr_fun hd u).symm.trans hu⟩
    · refine Eq.trans ?_ (DFunLike.congr_fun hd _).symm
      exact congrArg (differential (𝓡 2) (collarModel 2) _ _ ·)
        (map_smul (differential (𝓡 2) (𝓡 2) L.toDiffeomorph (S.point p).proj) _ _).symm
  image_inter_boundary := M.image_inter_boundary.trans (congrArg₂ (· ∪ ·)
    ((congrArg _ L.image_points.symm).trans (image_inFace_precomp M.bordism L _).symm) rfl)
  omega := RelativeCohomologyOne.map (ContinuousMap.id ↥M.graph.imageᶜ)
    (fun _ h ↦ (precomp_basePoints M.bordism L).subset h) M.omega
  omega_inFace f h hf := by
    refine Eq.trans ?_ (L.symm.omega_eq L.symm.punctured L.symm.mapsTo_punctured fun _ ↦ rfl)
    rw [← M.map_inPunctured_omega]
    refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm)
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun y ↦ Subtype.ext (hf y)) _ _ _
  omega_outFace f h hf := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_outFace f (fun _ hx ↦ (precomp_basePoints M.bordism L).subset (h hx)) hf)
  omega_meridian e γ hγ := by
    refine (congrArg (UnrolledWeightModule.weightDegree · (M.graph.strandColour e)) ?_).mpr
      (M.omega_meridian e γ hγ)
    exact (RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
      (congrArg _ (singularHomologyMap_id _))
  admissible x hx := (M.admissible x (inBoundary_precomp M.bordism L ▸ hx)).imp id
    fun ⟨γ, hγ, hn⟩ ↦ ⟨γ, hγ, fun m hm ↦ hn m
      (((RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
        (congrArg _ (singularHomologyMap_id _))).symm.trans hm)⟩

theorem IsDiffeomorphic.relabelIn {M N : DecoratedCobordism T U} (h : M.IsDiffeomorphic N)
    (L : Relabelling S T) : (M.relabelIn L).IsDiffeomorphic (N.relabelIn L) := by
  obtain ⟨hw, φ, hφ, hin, hout, hg, f, hf, hfv, hm⟩ := h
  refine ⟨hw, φ, hφ, fun x ↦ hin _, hout, hg, f, fun p hp ↦
    (precomp_basePoints N.bordism L).superset
      (hf ((precomp_basePoints M.bordism L).subset hp)), hfv, ?_⟩
  exact RelativeCohomologyOne.map_map_id hm _ _ _

/-- Relabelling the incoming surface and back. -/
theorem isDiffeomorphic_relabelIn_symm (M : DecoratedCobordism T U) (L : Relabelling S T) :
    M.IsDiffeomorphic ((M.relabelIn L).relabelIn L.symm) := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
    fun x ↦ congrArg M.bordism.inFace (L.toDiffeomorph.apply_symm_apply x).symm, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _,
    fun _ hp ↦ (precomp_basePoints (M.relabelIn L).bordism L.symm).superset
      ((precomp_basePoints M.bordism L).superset hp), fun _ ↦ rfl, ?_⟩
  exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    ((RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_id _))

/-- Two relabellings of the outgoing surface are one. -/
theorem isDiffeomorphic_relabel_relabel (M : DecoratedCobordism R S) (L : Relabelling S T)
    (L' : Relabelling T U) :
    ((M.relabel L).relabel L').IsDiffeomorphic (M.relabel (L.trans L')) := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _,
    fun _ hp ↦ (postcomp_basePoints M.bordism (L.trans L')).superset
      ((postcomp_basePoints M.bordism L).subset
        ((postcomp_basePoints (M.relabel L).bordism L').subset hp)), fun _ ↦ rfl, ?_⟩
  exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_map _ _ _ _ _).symm

/-- Relabelling both sides of the middle surface of a gluing gives a gluing with the same
result. -/
theorem IsGluing.relabel_middle {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S U}
    {M : DecoratedCobordism R U} (h : IsGluing M₁ M₂ M) (L : Relabelling S T) :
    IsGluing (M₁.relabel L) (M₂.relabelIn L.symm) M := by
  obtain ⟨hw, j₁, j₂, h₁, h₂, hu, hi, hmid, hin, hout, himg, hcp, hst, c, ⟨f₁, k₁, e₁, c₁⟩,
    ⟨f₂, k₂, e₂, c₂⟩, cM⟩ := h
  have hseam : (M₁.relabel L).bordism.outFace '' range T.basePoint =
      M₁.bordism.outFace '' range S.basePoint :=
    (congrArg _ L.range_basePoint.symm).trans (image_outFace_postcomp M₁.bordism L _)
  have hob : (M₁.relabel L).bordism.outBoundary = M₁.bordism.outBoundary :=
    L.toDiffeomorph.symm.surjective.range_comp fun y ↦ M₁.bordism.outCollar (y, 0)
  refine ⟨hw.trans ?_, j₁, j₂, h₁, h₂, hu, hi.trans (congrArg _ hob.symm), fun y ↦ hmid _, hin,
    hout, himg, hcp, hst,
    RelativeCohomologyOne.map (ContinuousMap.id M.Complement)
      (fun p hp ↦ hp.imp_right fun hb ↦ hseam ▸ hb) c,
    ⟨f₁, fun p hp ↦ (k₁ ((postcomp_basePoints M₁.bordism L).subset hp)).imp_right
      fun hb ↦ hseam.symm ▸ hb, e₁, ?_⟩,
    ⟨f₂, fun p hp ↦ (k₂ ((precomp_basePoints M₂.bordism L.symm).subset hp)).imp_right
      fun hb ↦ hseam.symm ▸ hb, e₂, ?_⟩, (RelativeCohomologyOne.map_map _ _ _ _ _).trans cM⟩
  · have ho : (M₁.relabel L).bordism.restrictOut =
        L.cohomologyEquiv.toLinearMap ∘ₗ M₁.bordism.restrictOut :=
      Bordism.restrictOut_postcomp M₁.bordism L.toDiffeomorph L.preserves
    have hi' : (M₂.relabelIn L.symm).bordism.restrictIn =
        L.cohomologyEquiv.toLinearMap ∘ₗ M₂.bordism.restrictIn :=
      Bordism.restrictIn_precomp M₂.bordism L.symm.toDiffeomorph L.symm.preserves
    have hpush : (M₁.relabel L).bordism.pushLagrangian R.lagrangian =
        (M₁.bordism.pushLagrangian R.lagrangian).map L.cohomologyEquiv.toLinearMap := by
      unfold Bordism.pushLagrangian
      rw [ho]
      exact Submodule.map_comp _ _ _
    have hpull : (M₂.relabelIn L.symm).bordism.pullLagrangian U.lagrangian =
        (M₂.bordism.pullLagrangian U.lagrangian).map L.cohomologyEquiv.toLinearMap := by
      unfold Bordism.pullLagrangian
      rw [hi']
      exact Submodule.map_comp _ _ _
    rw [hpush, hpull, L.lagrangian_eq_map]
    exact congrArg (M₁.weight + M₂.weight - ·) (maslovIndex_map L.cohomologyEquiv
      (ClosedOrientedManifold.cupForm_map L.toDiffeomorph L.preserves) _ _ _).symm
  · exact RelativeCohomologyOne.map_map_id c₁ _ _ _
  · exact RelativeCohomologyOne.map_map_id c₂ _ _ _

/-- A composite with a reparametrised second factor, read with the first factor reparametrised. -/
theorem IsComposite.relabel_left {W : DecoratedCobordism R S} {N : DecoratedCobordism T U}
    {C : DecoratedCobordism R U} (L : Relabelling S T) (h : IsComposite W (N.relabelIn L) C) :
    IsComposite (W.relabel L) N C := by
  obtain ⟨N₁, N₂, N₀, h₁, h₂, hC, hg⟩ := h
  exact ⟨N₁.relabel L, N₂.relabelIn L.symm, N₀, h₁.relabel L,
    (isDiffeomorphic_relabelIn_symm N L).trans (h₂.relabelIn L.symm), hC,
    hg.relabel_middle L⟩

end DecoratedCobordism

end Canon

end
