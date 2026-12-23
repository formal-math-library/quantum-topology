import Canon.Other.Proofs.Lemmas.Manifold.FramedLinkAlong
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Image
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.UnionAlong
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryReverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryTarget
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LinkImage
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RightUnit

/-!
# Core fillings from a band

A state of a decorated surface is its composite with the identity cylinder. Surgery on a band in
that cylinder is surgery inside the composite, so the composites of the state with the surgered
cylinders, the new core coloured, are core fillings of the state for one surgery, to which the
surgery trade applies.

## Main results

* `Canon.DecoratedSurface.BandSurgery.exists_coreFillings`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.BandSurgery

open DecoratedCobordism EmbeddedRibbonGraph DecoratedCobordism.IsCollarGluing

variable {r : ℕ} [r.AtLeastTwo] {T : DecoratedSurface r}

section Continuation

variable (B : T.BandSurgery) (W' : DecoratedCobordism (DecoratedSurface.empty r) T)

/-- The state continued by the surgered cylinder. -/
abbrev surgeredFilling : Bordism (DecoratedSurface.empty r).surface T.surface :=
  W'.bordism.comp B.manifold

/-- The new tube in the continued state. -/
abbrev fillingTube (_ : Fin 1) : Circle × ℂ → (B.surgeredFilling W').carrier :=
  (W'.bordism.gluing B.manifold).inr ∘ B.coreTube

/-- The gluing maps between the continued states: one undoes the surgery, the other does it. -/
private structure GluingMaps where
  undo : (B.surgeredFilling W').carrier → (W'.bordism.comp T.identityBordism).carrier
  doIt : (W'.bordism.comp T.identityBordism).carrier → (B.surgeredFilling W').carrier
  tube : Fin 1 → Circle × ℂ → (W'.bordism.comp T.identityBordism).carrier
  domain : Set (W'.bordism.comp T.identityBordism).carrier
  isSurgeryAlong : (B.surgeredFilling W').IsSurgeryAlong (W'.bordism.comp T.identityBordism)
    (B.fillingTube W') tube undo
  undo_inl : ∀ u, undo ((W'.bordism.gluing B.manifold).inl u) =
    (W'.bordism.gluing T.identityBordism).inl u
  undo_inr : ∀ m ∈ (coreCircle B.coreTube)ᶜ, undo ((W'.bordism.gluing B.manifold).inr m) =
    (W'.bordism.gluing T.identityBordism).inr (B.unglue m)
  doIt_inl : ∀ u, doIt ((W'.bordism.gluing T.identityBordism).inl u) =
    (W'.bordism.gluing B.manifold).inl u
  doIt_inr : ∀ p ∈ B.exterior, doIt ((W'.bordism.gluing T.identityBordism).inr p) =
    (W'.bordism.gluing B.manifold).inr (B.glue p)
  isOpen_domain : IsOpen domain
  isLocalDiffeomorphAt : ∀ p ∈ domain,
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ doIt p
  undo_doIt : ∀ p ∈ domain, undo (doIt p) = p
  notMem_core : ∀ p ∈ domain, ∀ i, doIt p ∉ coreCircle (B.fillingTube W' i)
  inl_mem : ∀ u, (W'.bordism.gluing T.identityBordism).inl u ∈ domain
  inr_mem : ∀ p ∈ B.exterior, (W'.bordism.gluing T.identityBordism).inr p ∈ domain

theorem iUnion_coreCircle_coreTube :
    (⋃ i : Fin 1, coreCircle (B.newTube i ∘ discConj)) = coreCircle B.coreTube :=
  (iUnion_congr fun i => by rw [Subsingleton.elim i 0]; rfl).trans (iUnion_const _)

private theorem nonempty_gluingMaps : Nonempty (GluingMaps B W') := by
  obtain ⟨ψ, h, hr, hl⟩ := B.isSurgeryAlong_unglue.exists_comp_right W'.bordism
  obtain ⟨ψi, hi, hir, hil⟩ := B.isSurgery.exists_comp_right W'.bordism
  set G := W'.bordism.gluing T.identityBordism
  set G₁ := W'.bordism.gluing B.manifold
  have hC : (⋃ _ : Fin 1, coreCircle B.tube)ᶜ = B.exterior := B.exterior_eq.symm
  have htube : (fun i => G₁.inr ∘ (B.newTube i ∘ discConj)) = B.fillingTube W' :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hcore : ∀ i, coreCircle (B.fillingTube W' i) = G₁.inr '' coreCircle B.coreTube :=
    fun i => by simp only [coreCircle, ← range_comp]; rfl
  have hV : ∀ p, G.inr p ∈ (⋃ _ : Fin 1, coreCircle (G.inr ∘ B.tube))ᶜ ↔ p ∈ B.exterior :=
    fun p => by
      refine ⟨fun h ⟨z, hz⟩ => h (mem_iUnion.2 ⟨0, z, congrArg G.inr hz⟩), fun h hm => h ?_⟩
      obtain ⟨_, z, hz⟩ := mem_iUnion.1 hm
      exact ⟨z, G.inr_injective hz⟩
  have hinl : ∀ u, G.inl u ∈ (⋃ _ : Fin 1, coreCircle (G.inr ∘ B.tube))ᶜ := fun u hm => by
    rw [iUnion_const] at hm
    obtain ⟨z, hz⟩ := hm
    obtain ⟨y, -, hy⟩ := G.inl_eq_inr_iff.1 hz.symm
    refine ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (B.isSurgery.range_subset 0 (mem_range_self (z, 0))) ?_
    rw [hy]
    exact T.identityBordism.inFace_mem_boundary y
  have hl' : ∀ u, ψ (ψi (G.inl u)) = G.inl u := fun u => by rw [hil, hl]
  have hr' : ∀ p ∈ B.exterior, ψ (ψi (G.inr p)) = G.inr p := fun p hp => by
    have hm : B.glue p ∈ (⋃ i, coreCircle (B.newTube i ∘ discConj))ᶜ := by
      rw [iUnion_coreCircle_coreTube]
      exact B.glue_notMem_core hp
    rw [hir p (hC.ge hp), hr _ hm, B.unglue_glue hp]
  refine ⟨⟨ψ, ψi, _, _, htube ▸ h, hl, fun m hm => hr m (by rwa [iUnion_coreCircle_coreTube]),
    hil, fun p hp => hir p (hC.ge hp), ?_, fun p hp => hi.isLocalDiffeomorphAt hp,
    fun p hp => ?_, fun p hp i hm => ?_, hinl, fun p hp => (hV p).2 hp⟩⟩
  · exact (isCompact_iUnion fun i => isCompact_range
      ((hi.gluing.link.tube i).isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  · rcases G.exists_inl_or_inr p with ⟨u, rfl⟩ | ⟨q, rfl⟩
    exacts [hl' u, hr' q ((hV q).1 hp)]
  · rw [hcore] at hm
    obtain ⟨m, hm, hme⟩ := hm
    rcases G.exists_inl_or_inr p with ⟨u, rfl⟩ | ⟨q, rfl⟩
    · rw [hil] at hme
      obtain ⟨y, -, rfl⟩ := G₁.inl_eq_inr_iff.1 hme.symm
      exact disjoint_left.1 (collarModel 2).disjoint_interior_boundary
        (B.isSurgeryAlong_unglue.range_subset 0 (by
          obtain ⟨z, hz⟩ := hm; exact ⟨(z, 0), hz⟩))
        (B.manifold.inFace_mem_boundary y)
    · rw [hir q (hC.ge ((hV q).1 hp))] at hme
      exact B.glue_notMem_core ((hV q).1 hp) (G₁.inr_injective hme ▸ hm)

/-- The framed core in the continued state is the image of that in the surgered cylinder. -/
private theorem straightCore_fillingTube (t : ℝ) :
    (B.surgeredFilling W').straightCore (B.fillingTube W' 0) t =
      tangentMap (collarModel 2) (collarModel 2) (W'.bordism.gluing B.manifold).inr
        (B.manifold.straightCore B.coreTube t) :=
  tangentMap_comp_at (g := (W'.bordism.gluing B.manifold).inr)
    (f := B.coreTube ∘ Link.tubeCover) _
    ((W'.bordism.contMDiff_gluing_inr B.manifold).mdifferentiable (by simp) _)
    (((CircleSurgery.isLocalDiffeomorph_tubeCover _).comp _ _
      ((B.isFramedLinkTubes_coreTube.tube 0).isLocalDiffeomorph _)).mdifferentiableAt (by simp))

private theorem mem_exterior_of_mem_image {p : T.Tube} (hp : p ∈ T.verticalGraph.image) :
    p ∈ B.exterior :=
  B.mem_exterior_of_mem_points (T.mem_image_verticalGraph.1 hp)

private theorem coreTube_notMem_boundary (q : Circle × ℂ) :
    B.coreTube q ∉ (collarModel 2).boundary B.manifold.carrier :=
  disjoint_left.1 (collarModel 2).disjoint_interior_boundary
    (B.isSurgery.range_newTube_subset 0 (mem_range_self (discConj q)))

variable {B W'} (M : GluingMaps B W') {C : DecoratedCobordism (DecoratedSurface.empty r) T}
  {Φ : (W'.bordism.comp T.identityBordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
  (hC : W'.IsCollarGluing T.identityCylinder C Φ)

/-- The gluing map undoing the surgery, into the continued state. -/
private abbrev GluingMaps.map
    (Φ : (W'.bordism.comp T.identityBordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      C.Carrier) : (B.surgeredFilling W').carrier → C.Carrier :=
  Φ ∘ M.undo

include hC in
private theorem GluingMaps.isSurgeryAlong_map :
    (B.surgeredFilling W').IsSurgeryAlong C.bordism (B.fillingTube W') (fun i => Φ ∘ M.tube i)
      (M.map Φ) :=
  M.isSurgeryAlong.map_target Φ hC.isOrientationPreserving
    (fun _ => Filter.Eventually.of_forall fun p => (hC.inCollar p).symm)
    fun _ => Filter.Eventually.of_forall fun p => (hC.outCollar p).symm

include hC in
private theorem GluingMaps.image_subset : C.graph.image ⊆ Φ '' M.domain := by
  rw [hC.image]
  rintro _ (⟨u, -, rfl⟩ | ⟨p, hp, rfl⟩)
  exacts [⟨_, M.inl_mem u, rfl⟩, ⟨_, M.inr_mem p (mem_exterior_of_mem_image B hp), rfl⟩]

private theorem GluingMaps.isLocalDiffeomorphAt_symm {y : C.Carrier} (hy : y ∈ Φ '' M.domain) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (M.doIt ∘ Φ.symm) y := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact (Φ.symm.isLocalDiffeomorph (Φ p)).comp _ _
    (by rw [Φ.symm_apply_apply]; exact M.isLocalDiffeomorphAt p hp)

private theorem GluingMaps.map_symm {y : C.Carrier} (hy : y ∈ Φ '' M.domain) :
    M.map Φ (M.doIt (Φ.symm y)) = y := by
  obtain ⟨p, hp, rfl⟩ := hy
  show Φ (M.undo (M.doIt (Φ.symm (Φ p)))) = Φ p
  rw [Φ.symm_apply_apply, M.undo_doIt p hp]

include hC in
/-- The graph of the continued state, read off the new core. -/
private theorem GluingMaps.exists_graph :
    ∃ G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (collarModel 2) (B.surgeredFilling W').carrier,
      IsCarriedBy (M.map Φ) G C.graph ∧ G.image ⊆ (⋃ i, coreCircle (B.fillingTube W' i))ᶜ ∧
      Disjoint G.image (range (B.fillingTube W' 0)) ∧
      G.strandsAlong (collarModel 2) id univ =
        W'.graph.strandsAlong (collarModel 2) (W'.bordism.gluing B.manifold).inl univ ∪
          T.verticalGraph.strandsAlong (collarModel 2)
            ((W'.bordism.gluing B.manifold).inr ∘ B.glue) univ ∧
      G.couponsAlong id = W'.graph.couponsAlong (W'.bordism.gluing B.manifold).inl := by
  set G₀ := W'.bordism.gluing T.identityBordism
  set G₁ := W'.bordism.gluing B.manifold
  let fi : C.Carrier → (B.surgeredFilling W').carrier := M.doIt ∘ Φ.symm
  have hCD := M.image_subset hC
  have hΦD : IsOpen (Φ '' M.domain) := Φ.toHomeomorph.isOpenMap _ M.isOpen_domain
  have hfi : ∀ y ∈ Φ '' M.domain, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ fi y :=
    fun y hy => M.isLocalDiffeomorphAt_symm hy
  have hψfi : ∀ y ∈ Φ '' M.domain, M.map Φ (fi y) = y := fun y hy => M.map_symm hy
  obtain ⟨G, -, hGi, hGc, hGcp, hGs⟩ := exists_image_of_injOn hΦD
    (fun y hy y' hy' e =>
      (hψfi y hy).symm.trans ((congrArg (M.map Φ) e).trans (hψfi y' hy')))
    (fun y hy => (hfi y hy).contMDiffAt.contMDiffWithinAt)
    (fun y hy => (bijective_differential (hfi y hy) (by simp)).1) C.graph hCD
  have hfl : ∀ u, fi (Φ (G₀.inl u)) = G₁.inl u := fun u =>
    (congrArg M.doIt (Φ.symm_apply_apply _)).trans (M.doIt_inl u)
  have hfr : ∀ p ∈ B.exterior, fi (Φ (G₀.inr p)) = G₁.inr (B.glue p) := fun p hp =>
    (congrArg M.doIt (Φ.symm_apply_apply _)).trans (M.doIt_inr p hp)
  have hGext : G.image ⊆ (⋃ i, coreCircle (B.fillingTube W' i))ᶜ := by
    rw [hGi]
    rintro _ ⟨y, hy, rfl⟩ hm
    obtain ⟨p, hp, rfl⟩ := hCD hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    change M.doIt (Φ.symm (Φ p)) ∈ _ at hi
    rw [Φ.symm_apply_apply] at hi
    exact M.notMem_core p hp i hi
  refine ⟨G, ?_, hGext, ?_, ?_, ?_⟩
  · have hsur := M.isSurgeryAlong_map hC
    exact hGc.symm_of_leftInverse hsur.gluing.link.isEmbeddedTubeFamily.isOpen_coresExterior hGext
      hsur.gluing.contMDiffOn (fun q hq => (bijective_differential
        (hsur.isLocalDiffeomorphAt (hGext hq)) (by simp)).1)
      fun y hy => ⟨(hfi y (hCD hy)).mdifferentiableAt (by simp),
        eventually_of_mem (hΦD.mem_nhds (hCD hy)) fun z hz => hψfi z hz⟩
  · rw [hGi]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨q, hq⟩
    rcases hC.image.le hy with ⟨u, -, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨z, -, hz⟩ := G₁.inl_eq_inr_iff.1 ((hq.trans (hfl u)).symm)
      exact coreTube_notMem_boundary B q (hz.symm ▸ B.manifold.inFace_mem_boundary z)
    · have hp' := mem_exterior_of_mem_image B hp
      have he : B.coreTube q = B.glue p := G₁.inr_injective (hq.trans (hfr p hp'))
      have hq0 : q.2 ≠ 0 := fun h0 => B.glue_notMem_core hp'
        ⟨q.1, (congrArg B.coreTube (Prod.ext rfl h0.symm : (q.1, (0 : ℂ)) = q)).trans he⟩
      rw [B.coreTube_eq_glue hq0] at he
      have hx := B.injOn_glue (B.tube_mem_exterior (exchangeCircles_snd_ne_zero
        ((map_ne_zero_iff _ Complex.conjCLE.injective).2 hq0))) hp' he
      exact B.range_band (B.tube_mem _).1 (Or.inl (hx ▸ T.mem_image_verticalGraph.1 hp))
  · have hfid : ∀ e, ∀ t ∈ C.graph.domain e, C.graph.curve e t ∈ (univ : Set C.Carrier) →
        MDifferentiableAt (collarModel 2) (collarModel 2) id (C.graph.curve e t) ∧
          MDifferentiableAt (collarModel 2) (collarModel 2) fi (id (C.graph.curve e t)) :=
      fun e t ht _ => ⟨mdifferentiableAt_id, (hfi _ (hCD (.inl (mem_iUnion.2
        ⟨e, t, ht, rfl⟩)))).mdifferentiableAt (by simp)⟩
    rw [hGs]
    refine (strandsAlong_comp_eq_image (T := C.graph) (h := id) (g := fi) hfid).trans ?_
    rw [hC.strands, Set.image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · refine (strandsAlong_comp_eq_image (T := W'.graph) (h := Φ ∘ G₀.inl) (g := fi)
        fun e t ht _ => ⟨(contMDiff_left (M₂ := T.identityCylinder) Φ).mdifferentiable
          (by simp) _, (hfi (Φ (G₀.inl (W'.graph.curve e t)))
            ⟨_, M.inl_mem _, rfl⟩).mdifferentiableAt (by simp)⟩).symm.trans ?_
      exact congrArg (fun f => W'.graph.strandsAlong (collarModel 2) f univ) (funext hfl)
    · refine (strandsAlong_comp_eq_image (T := T.verticalGraph) (h := Φ ∘ G₀.inr) (g := fi)
        fun e t ht _ => ⟨(contMDiff_right (M₂ := T.identityCylinder) Φ).mdifferentiable
          (by simp) _, (hfi (Φ (G₀.inr (T.verticalGraph.curve e t)))
            ⟨_, M.inr_mem _ (mem_exterior_of_mem_image B (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))),
              rfl⟩).mdifferentiableAt (by simp)⟩).symm.trans ?_
      exact strandsAlong_congr _ (fun p hp => eventually_of_mem
        (B.isOpen_exterior.mem_nhds (mem_exterior_of_mem_image B hp)) hfr) univ
  · rw [hGcp]
    refine (C.graph.couponsAlong_comp id fi).trans ?_
    rw [hC.coupons]
    have h0 : T.verticalGraph.couponsAlong (Φ ∘ G₀.inr) = ∅ :=
      have : IsEmpty (Fin T.verticalGraph.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
      range_eq_empty _
    refine (congrArg (_ '' ·) ((congrArg (_ ∪ ·) h0).trans (union_empty _))).trans ?_
    refine (W'.graph.couponsAlong_comp (Φ ∘ G₀.inl) fi).symm.trans ?_
    exact congrArg W'.graph.couponsAlong (funext hfl)

include hC in
/-- On a circle round the new core the class is minus that of the band core. -/
private theorem GluingMaps.omega_loop (b : C(Circle, C.Complement))
    (hb : ∀ w : Circle, (b w : C.Carrier) = M.map Φ (B.fillingTube W' 0 (1, (w : ℂ)))) :
    RelativeCohomologyOne.toHomologyHom C.omega (loopHomologyClass b) =
      -RelativeCohomologyOne.toHomologyHom T.omega (loopHomologyClass B.coreLoop) := by
  set G₀ := W'.bordism.gluing T.identityBordism
  obtain ⟨c₀, -, ⟨a₂, ha₂s, ha₂, hc₂⟩, hc₀⟩ := hC.exists_class
  have h1 : ∀ w : Circle, B.coreTube (1, (w : ℂ)) ∈ (coreCircle B.coreTube)ᶜ := fun w =>
    (B.isFramedLinkTubes_coreTube.tube 0).notMem (Circle.coe_ne_zero w)
  have hb' : ∀ w : Circle, (b w : C.Carrier) = Φ (G₀.inr (B.unglue (B.coreTube (1, (w : ℂ))))) :=
    fun w => (hb w).trans (congrArg Φ (M.undo_inr _ (h1 w)))
  let b' : C(Circle, ↥T.verticalGraph.imageᶜ) :=
    ⟨fun w => ⟨B.unglue (B.coreTube (1, (w : ℂ))), fun h => (b w).2 (by
        rw [hb', hC.image]
        exact .inr ⟨_, h, rfl⟩)⟩,
      (continuous_iff_continuousAt.2 fun w => ContinuousAt.comp
        (g := B.unglue) (f := fun v : Circle => B.coreTube (1, (v : ℂ)))
        (B.isLocalDiffeomorphAt_unglue (h1 w)).contMDiffAt.continuousAt
        ((B.isFramedLinkTubes_coreTube.tube 0).isOpenEmbedding.continuous.comp
          (continuous_const.prodMk continuous_subtype_val)).continuousAt).subtype_mk _⟩
  have hba : b = a₂.comp b' := ContinuousMap.ext fun w =>
    Subtype.ext ((hb' w).trans (ha₂ (b' w)).symm)
  rw [← hc₀]
  refine (RelativeCohomologyOne.toHomologyHom_map _ _ c₀ _).trans ?_
  refine (congrArg _ ((singularHomologyMap_loopHomologyClass _ b).trans
    ((congrArg loopHomologyClass ((ContinuousMap.id_comp b).trans hba)).trans
      (singularHomologyMap_loopHomologyClass a₂ b').symm))).trans ?_
  refine ((RelativeCohomologyOne.toHomologyHom_map a₂ ha₂s c₀ _).symm.trans
    (congrArg (fun c => RelativeCohomologyOne.toHomologyHom c (loopHomologyClass b'))
      hc₂)).trans ?_
  refine (RelativeCohomologyOne.toHomologyHom_map T.tubeProjection T.mapsTo_tubeProjection
    T.omega (loopHomologyClass b')).trans ?_
  refine (congrArg _ ((singularHomologyMap_loopHomologyClass _ b').trans
    (B.loopHomologyClass_meridian _ fun w => ?_))).trans (map_neg _ _)
  show (B.unglue (B.coreTube (1, (w : ℂ)))).1 =
    (B.unglue (B.coreTube (Link.tubeCover (0, (w : ℂ))))).1
  simp [Link.tubeCover]

variable {U : UnrolledWeightModule r}

variable {hU : UnrolledWeightModule.weightDegree
    (-RelativeCohomologyOne.toHomologyHom T.omega (loopHomologyClass B.coreLoop)) U}
  {V : DecoratedCobordism (DecoratedSurface.empty r) T}
  {ΦV : (W'.bordism.comp B.manifold).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ V.Carrier}
  (hV : W'.IsCollarGluing (B.cylinder U hU) V ΦV)

include hV in
/-- The strands of a composite with the surgered cylinder, read in the continued state. -/
private theorem strandsAlong_symm :
    V.graph.strandsAlong (collarModel 2) ΦV.symm univ =
      W'.graph.strandsAlong (collarModel 2) (W'.bordism.gluing B.manifold).inl univ ∪
        (B.graph U).strandsAlong (collarModel 2) (W'.bordism.gluing B.manifold).inr univ := by
  have hΦVd : MDifferentiable (collarModel 2) (collarModel 2) ΦV.symm :=
    ΦV.symm.mdifferentiable (by simp)
  refine (strandsAlong_comp_eq_image (T := V.graph) (h := id) (g := ΦV.symm)
    fun _ _ _ _ => ⟨mdifferentiableAt_id, hΦVd _⟩).trans ?_
  rw [hV.strands, Set.image_union]
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · rw [← strandsAlong_comp_eq_image fun _ _ _ _ =>
      ⟨(contMDiff_left (M₂ := B.cylinder U hU) ΦV).mdifferentiable (by simp) _, hΦVd _⟩]
    exact congrArg (fun f => W'.graph.strandsAlong (collarModel 2) f univ)
      (funext fun u => ΦV.symm_apply_apply _)
  · rw [← strandsAlong_comp_eq_image fun _ _ _ _ =>
      ⟨(contMDiff_right (M₂ := B.cylinder U hU) ΦV).mdifferentiable (by simp) _, hΦVd _⟩]
    exact congrArg (fun f => (B.graph U).strandsAlong (collarModel 2) f univ)
      (funext fun u => ΦV.symm_apply_apply _)

include hV in
/-- The composite with the surgered cylinder carries the core and the graph of the state. -/
private theorem isCarriedBy_symm {K : FramedLink (collarModel 2) (B.surgeredFilling W').carrier}
    (hKn : K.numComponents = 1)
    (hKband : ∀ i, K.band i = (B.surgeredFilling W').straightCore (B.fillingTube W' 0))
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) (B.surgeredFilling W').carrier}
    (hGs : G.strandsAlong (collarModel 2) id univ =
      W'.graph.strandsAlong (collarModel 2) (W'.bordism.gluing B.manifold).inl univ ∪
        T.verticalGraph.strandsAlong (collarModel 2)
          ((W'.bordism.gluing B.manifold).inr ∘ B.glue) univ)
    (hGcp : G.couponsAlong id = W'.graph.couponsAlong (W'.bordism.gluing B.manifold).inl)
    (hd : Disjoint (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      fun _ => U).1.image G.image) :
    IsCarriedBy ΦV.symm V.graph ((K.toRibbonGraph fun _ => U).1.union G hd) := by
  refine isCarriedBy_of_strandsAlong_eq ΦV.symm.contMDiff ΦV.symm.injective
    (fun p => (ΦV.symm.mfderivToContinuousLinearEquiv (by simp) p).injective) ?_ ?_
  · refine (strandsAlong_symm hV).trans ((congrArg (_ ∪ ·) ((B.strandsAlong_graph_comp U
      ((W'.bordism.contMDiff_gluing_inr B.manifold).mdifferentiable (by simp))).trans
      (congrArg (· ∪ _) (FramedLink.strandsAlong_toRibbonGraph_of_band
        (f := ((W'.bordism.gluing B.manifold).inr : _ → (B.surgeredFilling W').carrier))
        (W'.bordism.contMDiff_gluing_inr B.manifold)
        (W'.bordism.gluing B.manifold).inr_injective
        (fun p => (PreservesOrientation.bijective
          (W'.bordism.isOrientationPreserving_gluing_inr B.manifold p)).1)
        (B.coreFramedLink U) K (finCongr hKn.symm)
        (fun i t => (congrFun (hKband _) t).trans (straightCore_fillingTube B W' t)) U)))).trans ?_)
    refine (Set.union_left_comm _ _ _).trans ?_
    exact ((strandsAlong_id_graphUnion _ _ hd univ).trans (congrArg (_ ∪ ·) hGs)).symm
  · have hV' : V.graph.couponsAlong ΦV.symm =
        W'.graph.couponsAlong (W'.bordism.gluing B.manifold).inl := by
      refine (V.graph.couponsAlong_comp id ΦV.symm).trans ?_
      rw [hV.coupons]
      refine (congrArg (_ '' ·) ((congrArg (_ ∪ ·) (B.couponsAlong_graph U _)).trans
        (union_empty _))).trans ?_
      refine (W'.graph.couponsAlong_comp _ ΦV.symm).symm.trans ?_
      exact congrArg W'.graph.couponsAlong (funext fun u => ΦV.symm_apply_apply _)
    have hK' : (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
        fun _ => U).1.couponsAlong (id : (B.surgeredFilling W').carrier → _) = ∅ :=
      have : IsEmpty (Fin (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
          fun _ => U).1.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
      range_eq_empty _
    rw [couponsAlong_id_graphUnion]
    exact hV'.trans ((empty_union _).symm.trans (congrArg₂ (· ∪ ·) hK'.symm hGcp.symm))

/-- Off the core, the surgered cylinder projects to the complement of the vertical arcs. -/
private def projectionExterior : C(↥(B.graph U).imageᶜ, ↥T.verticalGraph.imageᶜ) :=
  ⟨fun p => ⟨B.unglue p.1, fun h => p.2 (B.mem_image_graph.2 (.inr
    ⟨_, h, (B.glue_unglue (B.notMem_core_of_notMem_image p.2)).2⟩))⟩,
    (continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := B.unglue) (f := Subtype.val)
      (B.isLocalDiffeomorphAt_unglue (B.notMem_core_of_notMem_image p.2)).contMDiffAt.continuousAt
      continuous_subtype_val.continuousAt).subtype_mk _⟩

private theorem mapsTo_projectionExterior :
    MapsTo (projectionExterior (B := B) (U := U)) (Subtype.val ⁻¹' (B.cylinder U hU).basePoints)
      (Subtype.val ⁻¹' T.identityCylinder.basePoints) := by
  rintro p (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
  · exact .inl ⟨y, hy, (T.identityBordism_inFace y).trans
      ((B.unglue_inFace y).symm.trans (congrArg B.unglue e))⟩
  · exact .inr ⟨y, hy, (T.identityBordism_outFace y).trans
      ((B.unglue_outFace y).symm.trans (congrArg B.unglue e))⟩

/-- The class of the surgered cylinder is that of the identity cylinder, carried back. -/
private theorem omega_cylinder :
    (B.cylinder U hU).omega = RelativeCohomologyOne.map (projectionExterior (B := B) (U := U))
      (mapsTo_projectionExterior (hU := hU)) T.identityCylinder.omega := by
  show RelativeCohomologyOne.map (B.projection U) (B.mapsTo_projection U) T.omega = _
  refine Eq.trans
    (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ _)
    (RelativeCohomologyOne.map_map (projectionExterior (B := B) (U := U))
      (mapsTo_projectionExterior (hU := hU)) T.tubeProjection T.mapsTo_tubeProjection T.omega).symm
  rfl

private theorem GluingMaps.undo_outFace (y : T.surface.carrier) :
    M.map Φ ((W'.bordism.gluing B.manifold).inr (B.manifold.outFace y)) =
      Φ ((W'.bordism.gluing T.identityBordism).inr (T.identityBordism.outFace y)) := by
  refine congrArg Φ ((M.undo_inr _ ?_).trans ?_)
  · rintro ⟨z, hz⟩
    refine coreTube_notMem_boundary B (z, 0) ?_
    rw [show B.coreTube (z, 0) = B.manifold.outFace y from hz]
    exact B.manifold.outFace_mem_boundary y
  · rw [B.unglue_outFace, T.identityBordism_outFace]

include hC hV in
/-- The class of a composite with the surgered cylinder is that of the state read along the map
undoing the surgery. -/
private theorem GluingMaps.omega_eq
    (R : C(V.Complement, C.Complement)) (hR₀ : ∀ p, (R p : C.Carrier) = M.map Φ (ΦV.symm p.1)) :
    ∃ hR : MapsTo R (Subtype.val ⁻¹' V.basePoints) (Subtype.val ⁻¹' C.basePoints),
      V.omega = RelativeCohomologyOne.map R hR C.omega := by
  set G₀ := W'.bordism.gluing T.identityBordism
  set G₁ := W'.bordism.gluing B.manifold
  obtain ⟨c₀, ⟨a₁, ha₁s, ha₁, hc₁⟩, ⟨a₂, ha₂s, ha₂, hc₂⟩, hc₀⟩ := hC.exists_class
  obtain ⟨cV, ⟨f₁, hf₁s, hf₁, hd₁⟩, ⟨f₂, hf₂s, hf₂, hd₂⟩, hcV⟩ := hV.exists_class
  have hout : ∀ y, M.map Φ (ΦV.symm (V.bordism.outFace y)) = C.bordism.outFace y := fun y => by
    refine ((congrArg (M.map Φ) ((congrArg ΦV.symm (hV.outCollar (y, 0))).trans
      (ΦV.symm_apply_apply _))).trans (M.undo_outFace y)).trans ?_
    exact (hC.outCollar (y, 0)).symm
  have hinF : ∀ y, M.map Φ (ΦV.symm (V.bordism.inFace y)) = C.bordism.inFace y := fun y => by
    refine (congrArg (M.map Φ) ((congrArg ΦV.symm (hV.inCollar (y, 0))).trans
      (ΦV.symm_apply_apply _))).trans ?_
    exact (congrArg Φ (M.undo_inl _)).trans (hC.inCollar (y, 0)).symm
  have hbase : ∀ p ∈ V.basePoints, M.map Φ (ΦV.symm p) ∈ C.basePoints := by
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [.inl ⟨y, hy, (hinF y).symm⟩, .inr ⟨y, hy, (hout y).symm⟩]
  have hR : MapsTo R (Subtype.val ⁻¹' V.basePoints) (Subtype.val ⁻¹' C.basePoints) :=
    fun p hp => show (R p : C.Carrier) ∈ C.basePoints from (hR₀ p).symm ▸ hbase p.1 hp
  refine ⟨hR, ?_⟩
  have hR' : MapsTo R
      (Subtype.val ⁻¹' (V.basePoints ∪ (ΦV ∘ G₁.inl) ''
        (W'.bordism.outFace '' range T.basePoint)))
      (Subtype.val ⁻¹' (C.basePoints ∪ (Φ ∘ G₀.inl) ''
        (W'.bordism.outFace '' range T.basePoint))) := by
    rintro p (hp | ⟨u, hu, hpu⟩)
    · exact .inl (hR hp)
    · exact .inr ⟨u, hu, ((congrArg (M.map Φ) ((congrArg ΦV.symm hpu.symm).trans
        (ΦV.symm_apply_apply _))).trans (congrArg Φ (M.undo_inl u))).symm.trans (hR₀ p).symm⟩
  have hkey : cV = RelativeCohomologyOne.map R hR' c₀ := by
    refine eq_of_restrict_halves (M₁ := W') (M₂ := B.cylinder U hU)
      (contMDiff_left (M₁ := W') (M₂ := B.cylinder U hU) ΦV).continuous
      (ΦV.injective.comp G₁.inl_injective)
      (contMDiff_right (M₁ := W') (M₂ := B.cylinder U hU) ΦV).continuous
      (ΦV.injective.comp G₁.inr_injective)
      (range_union (M₁ := W') (M₂ := B.cylinder U hU) ΦV)
      (range_inter (M₁ := W') (M₂ := B.cylinder U hU) ΦV)
      (fun y => congrArg ΦV (G₁.inl_collar_zero y))
      (fun y => (hV.inCollar (y, 0)).symm) (fun y => (hV.outCollar (y, 0)).symm) hV.image
      _ _ f₁ hf₁ hf₁s f₂ hf₂ hf₂s ?_ ?_
    · refine (hd₁.trans hc₁.symm).trans
        ((RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ c₀).trans
          (RelativeCohomologyOne.map_map _ _ _ _ c₀).symm)
      refine (ha₁ p).trans ((congrArg Φ (M.undo_inl p.1)).symm.trans ((hR₀ (f₁ p)).trans
        (congrArg (M.map Φ) ((congrArg ΦV.symm (hf₁ p)).trans (ΦV.symm_apply_apply _)))).symm)
    · refine (hd₂.trans ?_).trans (RelativeCohomologyOne.map_map _ _ _ _ c₀).symm
      refine Eq.trans ?_ ((RelativeCohomologyOne.map_map (projectionExterior (B := B) (U := U))
        (mapsTo_projectionExterior (hU := hU)) a₂ ha₂s c₀).trans
        (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ c₀))
      · exact (omega_cylinder (hU := hU)).trans
          (congrArg (RelativeCohomologyOne.map _ _) hc₂.symm)
      · refine (ha₂ _).trans ((congrArg Φ (M.undo_inr _
          (B.notMem_core_of_notMem_image p.2))).symm.trans ((hR₀ (f₂ p)).trans
          (congrArg (M.map Φ) ((congrArg ΦV.symm (hf₂ p)).trans
            (ΦV.symm_apply_apply _)))).symm)
  refine hcV.symm.trans ((congrArg (RelativeCohomologyOne.map _ _) hkey).trans ?_)
  refine ((RelativeCohomologyOne.map_map _ _ _ _ c₀).trans ?_).trans
    (congrArg (RelativeCohomologyOne.map R hR) hc₀)
  exact (RelativeCohomologyOne.map_congr (by ext; rfl) _ _ _).trans
    (RelativeCohomologyOne.map_map _ _ _ _ c₀).symm

include hC hV in
/-- The composites with the surgered cylinder are core fillings of the continued state. -/
private theorem GluingMaps.exists_isCoreFilling
    {K : FramedLink (collarModel 2) (B.surgeredFilling W').carrier}
    (hKn : K.numComponents = 1)
    (hKband : ∀ i, K.band i = (B.surgeredFilling W').straightCore (B.fillingTube W' 0))
    (hKi : K.image = ⋃ i, coreCircle (B.fillingTube W' i))
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) (B.surgeredFilling W').carrier}
    (hGψ : IsCarriedBy (M.map Φ) G C.graph)
    (hGext : G.image ⊆ (⋃ i, coreCircle (B.fillingTube W' i))ᶜ)
    (hGs : G.strandsAlong (collarModel 2) id univ =
      W'.graph.strandsAlong (collarModel 2) (W'.bordism.gluing B.manifold).inl univ ∪
        T.verticalGraph.strandsAlong (collarModel 2)
          ((W'.bordism.gluing B.manifold).inr ∘ B.glue) univ)
    (hGcp : G.couponsAlong id = W'.graph.couponsAlong (W'.bordism.gluing B.manifold).inl) :
    IsCoreFilling C (M.map Φ) G K (fun _ => U) V ΦV.symm := by
  have hsur := M.isSurgeryAlong_map hC
  have hd : Disjoint (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      fun _ => U).1.image G.image := by
    rw [FramedLink.image_toRibbonGraph, hKi]
    exact disjoint_right.2 fun q hq hm => hGext hq hm
  have hcar := isCarriedBy_symm hV hKn hKband hGs hGcp hd
  have hVimg : V.graph.image = ΦV '' ((K.toRibbonGraph (Coupon :=
      CouponColour (UnrolledWeightModule r)) fun _ => U).1.image ∪ G.image) := by
    refine Eq.trans ?_ (congrArg (ΦV '' ·)
      (hcar.image_eq.trans (EmbeddedRibbonGraph.image_union _ _ hd)))
    rw [← image_comp]
    exact ((image_congr fun p _ => ΦV.apply_symm_apply p).trans (image_id' _)).symm
  have hVe : ∀ p : V.Complement,
      ΦV.symm p.1 ∈ (⋃ i, coreCircle (B.fillingTube W' i))ᶜ ∧ ΦV.symm p.1 ∉ G.image := fun p =>
    ⟨fun hm => p.2 (hVimg.ge ⟨_, .inl (((FramedLink.image_toRibbonGraph K _).trans hKi).ge hm),
      ΦV.apply_symm_apply _⟩), fun hm => p.2 (hVimg.ge ⟨_, .inr hm, ΦV.apply_symm_apply _⟩)⟩
  have hRm : ∀ p : V.Complement, M.map Φ (ΦV.symm p.1) ∈ C.graph.imageᶜ := fun p hm => by
    obtain ⟨q, hq, hqe⟩ := hGψ.image_eq.ge hm
    exact (hVe p).2 (hsur.gluing.injOn (hGext hq) (hVe p).1 hqe ▸ hq)
  let R : C(V.Complement, C.Complement) :=
    ⟨fun p => ⟨M.map Φ (ΦV.symm p.1), hRm p⟩, (continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := M.map Φ) (f := fun q : V.Complement => ΦV.symm q.1)
        (hsur.isLocalDiffeomorphAt (hVe p).1).contMDiffAt.continuousAt
        (ΦV.symm.continuous.comp continuous_subtype_val).continuousAt).subtype_mk _⟩
  obtain ⟨hR, homega⟩ := M.omega_eq hC hV R fun _ => rfl
  refine ⟨hV.isOrientationPreserving.symm_diffeomorph, fun y => ?_, ⟨hd, hcar⟩,
    fun f g hf hg hfp hgp => ?_⟩
  · exact (congrArg ΦV.symm (hV.outCollar (y, 0))).trans (ΦV.symm_apply_apply _)
  · rw [homega]
    refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ _)
    show M.map Φ (ΦV.symm (f p).1) = _
    rw [hfp, hgp]

end Continuation

/-- The surgered cylinders continue a state to core fillings of one diffeomorphic to it, for one
surgery and with one weight, the new core carrying the colour. -/
theorem exists_coreFillings (B : T.BandSurgery)
    (W : DecoratedCobordism (DecoratedSurface.empty r) T) :
    ∃ (W₀ : DecoratedCobordism (DecoratedSurface.empty r) T)
      (x : Bordism (DecoratedSurface.empty r).surface T.surface)
      (σ : Fin 1 → Circle × ℂ → x.carrier) (σ' : Fin 1 → Circle × ℂ → W₀.Carrier)
      (ψ : x.carrier → W₀.Carrier)
      (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (collarModel 2) x.carrier)
      (K : FramedLink (collarModel 2) x.carrier) (n : ℤ),
      W.IsDiffeomorphic W₀ ∧ x.IsSurgeryAlong W₀.bordism σ σ' ψ ∧
      EmbeddedRibbonGraph.IsCarriedBy ψ G W₀.graph ∧ Disjoint G.image (range (σ 0)) ∧
      K.numComponents = 1 ∧ (∀ i, K.band i = x.straightCore (σ 0)) ∧
      (∀ b : C(Circle, W₀.Complement),
        (∀ w : Circle, (b w : W₀.Carrier) = ψ (σ 0 (1, (w : ℂ)))) →
        RelativeCohomologyOne.toHomologyHom W₀.omega (loopHomologyClass b) =
          -RelativeCohomologyOne.toHomologyHom T.omega (loopHomologyClass B.coreLoop)) ∧
      ∀ U hU, ∃ V, IsComposite W (B.cylinder U hU) V ∧ V.weight = n ∧
        ∃ φ, IsCoreFilling W₀ ψ G K (fun _ => U) V φ := by
  obtain ⟨W', hWW', hW', -⟩ := W.exists_adaptedCollars
  obtain ⟨C, Φ, hC⟩ := exists_isCollarGluing W' T.identityCylinder hW'
    T.hasAdaptedInCollar_identityCylinder
  obtain ⟨M⟩ := nonempty_gluingMaps B W'
  obtain ⟨G, hGψ, hGext, hdisj, hGs, hGcp⟩ := M.exists_graph hC
  have hS := M.isSurgeryAlong
  obtain ⟨K, e, hKb, hKi⟩ := (B.surgeredFilling W').exists_coreLink (σ := B.fillingTube W')
    (fun i => (hS.gluing.link.tube i).isLocalDiffeomorph)
    (fun i => (hS.gluing.link.tube i).isOpenEmbedding.injective) hS.gluing.link.disjoint
  have hKn : K.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  have hKband : ∀ i, K.band i = (B.surgeredFilling W').straightCore (B.fillingTube W' 0) :=
    fun i => by
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [hKb, Subsingleton.elim j 0]
  refine ⟨C, B.surgeredFilling W', B.fillingTube W', _, M.map Φ, G, K,
    W'.weight + 0 - maslovIndex T.surface.cupForm
      (W'.bordism.pushLagrangian (DecoratedSurface.empty r).lagrangian) T.lagrangian
      (B.manifold.pullLagrangian T.lagrangian),
    hWW'.trans ((isComposite_identityCylinder W').isDiffeomorphic
      ⟨W', T.identityCylinder, C, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
        isDiffeomorphic_refl _, hC.isGluing⟩),
    M.isSurgeryAlong_map hC, hGψ, hdisj, hKn, hKband, fun b hb => M.omega_loop hC b hb,
    fun U hU => ?_⟩
  obtain ⟨V, ΦV, hV⟩ := exists_isCollarGluing W' (B.cylinder U hU) hW'
    (B.hasAdaptedInCollar_cylinder U hU)
  exact ⟨V, ⟨W', B.cylinder U hU, V, hWW', isDiffeomorphic_refl _, isDiffeomorphic_refl _,
    hV.isGluing⟩, hV.weight, ΦV.symm,
    M.exists_isCoreFilling hC hV hKn hKband hKi hGψ hGext hGs hGcp⟩

end Canon.DecoratedSurface.BandSurgery

end
