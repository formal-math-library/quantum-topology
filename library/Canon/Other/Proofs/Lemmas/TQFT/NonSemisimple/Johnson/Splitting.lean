import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.RangeDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.AlongComp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SplitPieces
import Canon.Other.Proofs.TQFT.NonSemisimple.ClosedValue

/-!
# A closed triple split along a regular level

The state and the test cut off by a split triple glue to a closed decorated manifold whose one
component is the triple. States of one level, also for two graphs in one manifold, live on one
manifold with boundary.

## Main results

* `Canon.ColouredTriple.IsSplitState.exists_isGluing`,
  `Canon.ColouredTriple.IsSplit.exists_isGluing`;
* `Canon.ColouredTriple.IsSplitState.exists_diffeomorph`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {S : DecoratedSurface r}
  {f : X.manifold.carrier → ℝ} {e : S.surface.carrier → X.manifold.carrier}
  {c : X.LevelClass S e} {W : DecoratedCobordism (DecoratedSurface.empty r) S}
  {N : DecoratedCobordism S (DecoratedSurface.empty r)}
  {jW : W.Carrier → X.manifold.carrier} {jN : N.Carrier → X.manifold.carrier}

/-- A state and a test of one level of a connected split triple glue to a closed decorated
manifold of which the triple is the one component. -/
theorem IsSplitState.exists_isGluing [ConnectedSpace X.manifold.carrier]
    [Nonempty S.surface.carrier] (hW : X.IsSplitState S f e c W jW)
    (hN : X.IsSplitTest S f e c N jN) (h : X.IsSplit S f e)
    (hc : RelativeCohomologyOne.toHomologyHom c = X.omega) :
    ∃ C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      DecoratedCobordism.IsGluing W N C ∧
        ∃ ι, C.IsComponentDecomposition (n := 1) (fun _ => X) fun _ => ι := by
  set B : Bordism (DecoratedSurface.empty r).surface (DecoratedSurface.empty r).surface :=
    closedBordism 2 X.manifold
  let ψ : X.manifold.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ B.carrier :=
    closedBordismDiffeomorph 2 X.manifold
  have hψ : IsOrientationPreserving X.manifold.orientation B.orientation ψ :=
    isOrientationPreserving_closedBordismDiffeomorph 2 X.manifold
  have hψd : MDifferentiable (𝓡 3) (collarModel 2) ψ := ψ.mdifferentiable (by simp)
  have : Nonempty B.carrier := ⟨ψ (e (Classical.arbitrary _))⟩
  have hib : ∀ x, Bijective (differential (collarModel 2) (𝓡 3) ψ.symm x) := fun x =>
    bijective_differential (ψ.symm.isLocalDiffeomorph x) (by simp)
  have hr : X.graph.image ⊆ range ψ.symm := fun x _ => ψ.symm.surjective x
  have hint : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, range ψ.symm ∈ nhds (X.graph.coupon k q) :=
    fun k q _ => Filter.mem_of_superset Filter.univ_mem fun x _ => ψ.symm.surjective x
  set G := X.graph.lift ψ.symm.contMDiff ψ.symm.injective hib hr hint
  have hGsymm : ψ.symm '' G.image = X.graph.image :=
    X.graph.image_image_lift ψ.symm.contMDiff ψ.symm.injective hib hr hint
  have hGimg : G.image = ψ '' X.graph.image := by
    rw [← hGsymm, image_image]
    simp
  let k : C(↥G.imageᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun p => ⟨ψ.symm p.1, fun hp => p.2 (hGimg.superset ⟨_, hp, ψ.apply_symm_apply p.1⟩)⟩,
      (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hnb : ∀ x, x ∉ B.inFace '' range (DecoratedSurface.empty r).basePoint ∪
      B.outFace '' range (DecoratedSurface.empty r).basePoint := by
    rintro x (⟨_, ⟨i, -⟩, -⟩ | ⟨_, ⟨i, -⟩, -⟩) <;> exact i.elim0
  have hk : MapsTo k (Subtype.val ⁻¹' (B.inFace '' range (DecoratedSurface.empty r).basePoint ∪
      B.outFace '' range (DecoratedSurface.empty r).basePoint))
      (Subtype.val ⁻¹' (e '' range S.basePoint)) := fun p hp => (hnb _ hp).elim
  have hno : Fin X.graph.numEnds → False := fun i => (Fin.cast X.isClosed i).elim0
  have : IsEmpty (Fin X.graph.numEnds) := ⟨hno⟩
  have : IsEmpty (Fin (DecoratedSurface.empty r).numPoints) := ⟨fun i => i.elim0⟩
  have hbd : (collarModel 2).boundary B.carrier = ∅ :=
    eq_empty_of_forall_notMem fun w hw =>
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).1
        (isInteriorPoint_closedBordism w)) hw
  have hpre : ∀ x, connectedComponent x = (univ : Set B.carrier) := fun x => by
    have : PreconnectedSpace B.carrier := by
      refine preconnectedSpace_iff_univ.2 ?_
      rw [← ψ.surjective.range_eq]
      exact isPreconnected_range ψ.continuous
    exact PreconnectedSpace.connectedComponent_eq_univ x
  let C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) := {
    bordism := B
    weight := W.weight + N.weight - maslovIndex S.surface.cupForm
      (W.bordism.pushLagrangian (DecoratedSurface.empty r).lagrangian) S.lagrangian
      (N.bordism.pullLagrangian (DecoratedSurface.empty r).lagrangian)
    graph := G
    endEquiv := Equiv.equivOfIsEmpty (Fin X.graph.numEnds) _
    isMarkedEnd := fun i b n _ => (hno n).elim
    image_inter_boundary := by
      rw [hbd, inter_empty, eq_comm, union_empty_iff]
      constructor <;> exact image_eq_empty.2 (range_eq_empty _)
    omega := RelativeCohomologyOne.map k hk c
    omega_inFace := fun _ _ _ => DecoratedCobordism.ClosedExample.eq_of_empty _ _
    omega_outFace := fun _ _ _ => DecoratedCobordism.ClosedExample.eq_of_empty _ _
    omega_meridian := fun s γ hγ => by
      have hmer : IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve s)
          (X.graph.domain s) (k.comp γ) :=
        hγ.map_isLocalDiffeomorph (a' := X.graph.curve s) ψ.symm.isLocalDiffeomorph ψ.symm.injective
          hψ.symm_diffeomorph
          (fun x => ⟨fun hx => hGimg.superset ⟨_, hx, ψ.apply_symm_apply x⟩,
            fun hx => hGsymm.subset ⟨x, hx, rfl⟩⟩)
          strictMono_id continuous_id (mapsTo_id _)
          (fun t ht => congrArg (fun q : TangentBundle (𝓡 3) X.manifold.carrier => q.proj)
            (X.graph.tangentMap_band_lift ψ.symm.contMDiff ψ.symm.injective hib hr hint s ht))
          (fun w => rfl)
      rw [RelativeCohomologyOne.toHomologyHom_map, hc, singularHomologyMap_loopHomologyClass]
      refine (congrArg (UnrolledWeightModule.weightDegree _) ?_).mp (h.isCompatible s _ hmer)
      rcases s with i | i <;> rfl
    admissible := fun x _ => by
      have hx0 : f (e (Classical.arbitrary S.surface.carrier)) ≤ 0 :=
        le_of_eq (h.range_param.subset ⟨_, rfl⟩)
      rcases h.admissible _ hx0 with ⟨s, hs, -⟩ | ⟨γ, -, hne⟩
      · refine .inl ⟨s, ?_, (hpre x).symm ▸ mem_univ _⟩
        rcases s with i | i <;> exact hs
      · have hq : ∀ w, ψ (γ w : X.manifold.carrier) ∉ G.image := fun w hw => by
          obtain ⟨y, hy, hyw⟩ := hGimg.subset hw
          exact (γ w).2 (ψ.injective hyw ▸ hy)
        refine .inr ⟨⟨fun w => ⟨_, hq w⟩,
          (ψ.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩,
          (hpre x).symm ▸ mem_univ _, fun m hm => hne m ?_⟩
        rw [RelativeCohomologyOne.toHomologyHom_map, hc,
          singularHomologyMap_loopHomologyClass] at hm
        refine Eq.trans (congrArg (fun δ => X.omega (loopHomologyClass δ)) ?_) hm
        exact ContinuousMap.ext fun w => Subtype.ext (ψ.symm_apply_apply _).symm }
  have hu : range (ψ ∘ jW) ∪ range (ψ ∘ jN) = univ := by
    rw [range_comp, range_comp, ← image_union, hW.range_eq, hN.range_eq, ← ofPred_or]
    simp [le_total]
  have hd : ∀ {M : Type} [TopologicalSpace M]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
      [IsManifold (collarModel 2) ∞ M] {o : ManifoldOrientation (collarModel 2) M}
      {j : M → X.manifold.carrier}, ContMDiff (collarModel 2) (𝓡 3) ∞ j → Injective j →
      IsOrientationPreserving o X.manifold.orientation j →
      ContMDiff (collarModel 2) (collarModel 2) ∞ (ψ ∘ j) ∧ Injective (ψ ∘ j) ∧
        (∀ x, Injective (differential (collarModel 2) (collarModel 2) (ψ ∘ j) x)) ∧
        IsOrientationPreserving o B.orientation (ψ ∘ j) := fun {M} _ _ _ o j hj hji hjo => by
    have ho : IsOrientationPreserving o B.orientation (ψ ∘ j) :=
      hψ.comp hjo hψd fun x => (hj x).mdifferentiableAt (by simp)
    exact ⟨ψ.contMDiff.comp hj, ψ.injective.comp hji,
      fun x => (PreservesOrientation.bijective (ho x)).1, ho⟩
  have hcoup : G.couponsAlong id =
      (fun q => (q.1, ψ ∘ q.2)) '' X.graph.couponsAlong id := by
    rw [← X.graph.couponsAlong_lift ψ.symm.contMDiff ψ.symm.injective hib hr hint]
    unfold EmbeddedRibbonGraph.couponsAlong
    rw [← range_comp]
    exact congrArg range (funext fun i => Prod.ext rfl
      (funext fun p => (ψ.apply_symm_apply _).symm))
  have hstr : G.strandsAlong (collarModel 2) id univ =
      X.graph.strandsAlong (collarModel 2) ψ univ := by
    rw [show (id : B.carrier → B.carrier) = ψ ∘ ψ.symm from
        funext fun p => (ψ.apply_symm_apply p).symm,
      G.strandsAlong_comp_eq_image (J := 𝓡 3) fun _ _ _ _ =>
        ⟨ψ.symm.mdifferentiable (by simp) _, hψd _⟩,
      X.graph.strandsAlong_lift ψ.symm.contMDiff ψ.symm.injective hib hr hint,
      ← X.graph.strandsAlong_comp_eq_image fun _ _ _ _ => ⟨mdifferentiableAt_id, hψd _⟩, comp_id]
  refine ⟨C, ⟨rfl, ψ ∘ jW, ψ ∘ jN, hd hW.contMDiff hW.injective hW.isOrientationPreserving,
    hd hN.contMDiff hN.injective hN.isOrientationPreserving, hu, ?_, fun y => ?_,
    fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x,
    fun z => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) z, ?_, ?_, ?_, ?_⟩,
    ψ, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨p, rfl⟩, q, hq⟩
      have h0 : f (jW p) = 0 := le_antisymm (hW.range_eq.subset ⟨p, rfl⟩)
        (ψ.injective hq ▸ hN.range_eq.subset ⟨q, rfl⟩)
      obtain ⟨y, hy⟩ := h.range_param.superset h0
      exact ⟨_, ⟨y, rfl⟩, congrArg ψ ((hW.apply_outFace y).trans hy)⟩
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨mem_range_self _, N.bordism.inFace y,
        congrArg ψ ((hN.apply_inFace y).trans (hW.apply_outFace y).symm)⟩
  · exact congrArg ψ ((hW.apply_outFace y).trans (hN.apply_inFace y).symm)
  · rw [image_comp, image_comp, ← image_union, hW.image_graph, hN.image_graph,
      ← inter_union_distrib_left, ← ofPred_or]
    refine hGimg.trans ?_
    simp [le_total]
  · rw [show W.graph.couponsAlong (ψ ∘ jW) = (fun q => (q.1, ψ ∘ q.2)) '' W.graph.couponsAlong jW
      by unfold EmbeddedRibbonGraph.couponsAlong; rw [← range_comp]; rfl,
      show N.graph.couponsAlong (ψ ∘ jN) = (fun q => (q.1, ψ ∘ q.2)) '' N.graph.couponsAlong jN
      by unfold EmbeddedRibbonGraph.couponsAlong; rw [← range_comp]; rfl,
      ← image_union, hW.couponsAlong_eq, hN.couponsAlong_eq]
    refine hcoup.trans (congrArg _ (subset_antisymm ?_
      (union_subset (fun q hq => hq.1) fun q hq => hq.1)))
    rintro _ ⟨i, rfl⟩
    have hzero : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (X.graph.coupon i p) ≠ 0 := h.coupon_ne_zero i
    have hpre' : IsPreconnected (Icc (0 : ℝ × ℝ) 1) :=
      Icc_prod_eq (0 : ℝ × ℝ) 1 ▸ isPreconnected_Icc.prod isPreconnected_Icc
    by_cases hle : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (X.graph.coupon i p) ≤ 0
    · exact .inl ⟨⟨i, rfl⟩, by rintro _ ⟨p, rfl⟩; exact hle p.1 p.2⟩
    refine .inr ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    by_contra hp
    push Not at hle
    obtain ⟨q, hq, hqp⟩ := hle
    obtain ⟨z, hz, hz0⟩ := hpre'.intermediate_value p.2 hq
      (h.contMDiff_fun.continuous.comp (X.graph.smooth_coupon i).continuous).continuousOn
      ⟨le_of_lt (not_le.1 hp), hqp.le⟩
    exact hzero z hz hz0
  · rw [W.graph.strandsAlong_comp_eq_image (J := 𝓡 3)
        fun _ _ _ _ => ⟨hW.contMDiff.mdifferentiable (by simp) _, hψd _⟩,
      N.graph.strandsAlong_comp_eq_image (J := 𝓡 3)
        fun _ _ _ _ => ⟨hN.contMDiff.mdifferentiable (by simp) _, hψd _⟩,
      hW.strandsAlong_eq, hN.strandsAlong_eq, ← image_union]
    refine hstr.trans ?_
    rw [show X.graph.strandsAlong (collarModel 2) ψ univ =
      X.graph.strandsAlong (collarModel 2) (ψ ∘ id) univ from rfl,
      X.graph.strandsAlong_comp_eq_image (J := 𝓡 3) fun _ _ _ _ => ⟨mdifferentiableAt_id, hψd _⟩]
    refine congrArg _ (subset_antisymm ?_ ?_)
    · rintro q ⟨s, t, ht, -, rfl⟩
      rcases le_total (f (X.graph.curve s t)) 0 with hs | hs
      · exact .inl ⟨s, t, ht, hs, rfl⟩
      · exact .inr ⟨s, t, ht, hs, rfl⟩
    · rintro q (⟨s, t, ht, -, rfl⟩ | ⟨s, t, ht, -, rfl⟩) <;>
        exact ⟨s, t, ht, mem_univ _, rfl⟩
  · have hmem : ∀ p : B.carrier,
        p ∈ B.inFace '' range (DecoratedSurface.empty r).basePoint ∪
          B.outFace '' range (DecoratedSurface.empty r).basePoint ∪
          (ψ ∘ jW) '' (W.bordism.outFace '' range S.basePoint) ↔
        ψ.symm p ∈ e '' range S.basePoint := fun p => by
      refine ⟨fun hp => ?_, fun ⟨y, hy, hye⟩ => .inr ⟨_, ⟨y, hy, rfl⟩, ?_⟩⟩
      · rcases hp with hp | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        · exact (hnb _ hp).elim
        · exact ⟨y, hy, ((ψ.symm_apply_apply _).trans (hW.apply_outFace y)).symm⟩
      · show ψ (jW (W.bordism.outFace y)) = p
        rw [hW.apply_outFace, hye, ψ.apply_symm_apply]
    have hk' : MapsTo k (Subtype.val ⁻¹'
        (C.basePoints ∪ (ψ ∘ jW) '' (W.bordism.outFace '' range S.basePoint)))
        (Subtype.val ⁻¹' (e '' range S.basePoint)) := fun p hp => (hmem p.1).1 hp
    have hWc : ∀ p : W.Complement, ψ (jW p.1) ∉ G.image := fun p hp => by
      obtain ⟨x, hx, hxe⟩ := hGimg.subset hp
      obtain ⟨q, hq, hqe⟩ := hW.image_graph.superset
        ⟨ψ.injective hxe ▸ hx, hW.range_eq.subset ⟨p.1, rfl⟩⟩
      exact p.2 (hW.injective hqe ▸ hq)
    have hNc : ∀ p : N.Complement, ψ (jN p.1) ∉ G.image := fun p hp => by
      obtain ⟨x, hx, hxe⟩ := hGimg.subset hp
      obtain ⟨q, hq, hqe⟩ := hN.image_graph.superset
        ⟨ψ.injective hxe ▸ hx, hN.range_eq.subset ⟨p.1, rfl⟩⟩
      exact p.2 (hN.injective hqe ▸ hq)
    let fW : C(W.Complement, C.Complement) :=
      ⟨fun p => ⟨ψ (jW p.1), hWc p⟩,
        (ψ.continuous.comp (hW.contMDiff.continuous.comp continuous_subtype_val)).subtype_mk _⟩
    let fN : C(N.Complement, C.Complement) :=
      ⟨fun p => ⟨ψ (jN p.1), hNc p⟩,
        (ψ.continuous.comp (hN.contMDiff.continuous.comp continuous_subtype_val)).subtype_mk _⟩
    have hfW : MapsTo fW (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹'
        (C.basePoints ∪ (ψ ∘ jW) '' (W.bordism.outFace '' range S.basePoint))) := by
      rintro p (⟨_, ⟨i, -⟩, -⟩ | hp)
      · exact i.elim0
      · exact .inr ⟨p.1, hp, rfl⟩
    have hfN : MapsTo fN (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹'
        (C.basePoints ∪ (ψ ∘ jW) '' (W.bordism.outFace '' range S.basePoint))) := by
      rintro p (⟨y, hy, hp⟩ | ⟨_, ⟨i, -⟩, -⟩)
      · exact .inr ⟨_, ⟨y, hy, rfl⟩, congrArg ψ ((hW.apply_outFace y).trans
          ((hN.apply_inFace y).symm.trans (congrArg jN hp)))⟩
      · exact i.elim0
    refine ⟨RelativeCohomologyOne.map k hk' c, ⟨fW, hfW, fun p => rfl, ?_⟩,
      ⟨fN, hfN, fun p => rfl, ?_⟩, ?_⟩
    · rw [RelativeCohomologyOne.map_map]
      exact hW.map_class (k.comp fW) _ fun p => ψ.symm_apply_apply _
    · rw [RelativeCohomologyOne.map_map]
      exact hN.map_class (k.comp fN) _ fun p => ψ.symm_apply_apply _
    · exact (RelativeCohomologyOne.map_map _ _ _ _ c).trans rfl
  · have hq : ∀ p : ↥X.graph.imageᶜ, ψ p.1 ∉ G.image := fun p hp => by
      obtain ⟨x, hx, hxe⟩ := hGimg.subset hp
      exact p.2 (ψ.injective hxe ▸ hx)
    refine ⟨fun _ => inferInstance, fun _ => ψ.isLocalDiffeomorph, fun _ => hψ,
      ⟨fun p q hpq => Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (ψ.injective hpq)),
        fun w => ⟨⟨0, ψ.symm w⟩, ψ.apply_symm_apply w⟩⟩, ?_, ?_, ?_, fun _ =>
      ⟨⟨fun p => ⟨ψ p.1, hq p⟩, (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩,
        fun _ => rfl, fun z => ?_⟩⟩
    · exact hGimg.trans (iUnion_const _).symm
    · exact hcoup.trans ((range_comp _ _).symm.trans (iUnion_const _).symm)
    · exact hstr.trans (iUnion_const _).symm
    · show X.omega z = RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map k hk c) _
      rw [RelativeCohomologyOne.toHomologyHom_map, hc, ← singularHomologyMap_comp]
      conv_lhs => rw [← singularHomologyMap_id (a := z)]
      exact congrArg (fun φ => X.omega (singularHomologyMap 1 φ z))
        (ContinuousMap.ext fun p => Subtype.ext (ψ.symm_apply_apply _).symm)

/-- A connected split triple is glued from a state and a test of its level. -/
theorem IsSplit.exists_isGluing [ConnectedSpace X.manifold.carrier] [Nonempty S.surface.carrier]
    (h : X.IsSplit S f e) (hc : RelativeCohomologyOne.toHomologyHom c = X.omega) :
    ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) S)
      (N : DecoratedCobordism S (DecoratedSurface.empty r))
      (C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (jW : W.Carrier → X.manifold.carrier) (jN : N.Carrier → X.manifold.carrier),
      X.IsSplitState S f e c W jW ∧ X.IsSplitTest S f e c N jN ∧
        DecoratedCobordism.IsGluing W N C ∧
        ∃ ι, C.IsComponentDecomposition (n := 1) (fun _ => X) fun _ => ι := by
  obtain ⟨W, jW, hW⟩ := h.exists_isSplitState hc
  obtain ⟨N, jN, hN⟩ := h.exists_isSplitTest hc
  obtain ⟨C, hg, hd⟩ := hW.exists_isGluing hN h hc
  exact ⟨W, N, C, jW, jN, hW, hN, hg, hd⟩

/-- States of one level, also of two triples on one manifold, live on one manifold with
boundary: a diffeomorphism between them commutes with the inclusions. -/
theorem IsSplitState.exists_diffeomorph
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} {hG : G.numEnds = 0}
    {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {c' : (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).LevelClass S e}
    {W' : DecoratedCobordism (DecoratedSurface.empty r) S} {j' : W'.Carrier → X.manifold.carrier}
    (hW : X.IsSplitState S f e c W jW)
    (hW' : (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsSplitState S f e c' W' j') :
    ∃ Φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W'.Carrier,
      IsOrientationPreserving W.bordism.orientation W'.bordism.orientation Φ ∧
      (∀ p, j' (Φ p) = jW p) ∧ ∀ y, Φ (W.bordism.outFace y) = W'.bordism.outFace y := by
  have hb : ∀ p, Bijective (differential (collarModel 2) (𝓡 3) jW p) := fun p =>
    PreservesOrientation.bijective (hW.isOrientationPreserving p)
  have hb' : ∀ p, Bijective (differential (collarModel 2) (𝓡 3) j' p) := fun p =>
    PreservesOrientation.bijective (hW'.isOrientationPreserving p)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv hW.contMDiff hW.injective
    hb hW'.contMDiff hW'.injective hb'
    (hW.range_eq.trans hW'.range_eq.symm)
  refine ⟨Φ, fun p => ?_, hΦ, fun y => hW'.injective
    ((hΦ _).trans ((hW.apply_outFace y).trans (hW'.apply_outFace y).symm))⟩
  exact PreservesOrientationAt.of_comp_left (hW'.isOrientationPreserving _)
    (PreservesOrientationAt.congr (hW.isOrientationPreserving p) (.of_forall hΦ))
    ((hW'.contMDiff _).mdifferentiableAt (by simp)) ((Φ.mdifferentiable (by simp)) p)

end ColouredTriple

end Canon

end
