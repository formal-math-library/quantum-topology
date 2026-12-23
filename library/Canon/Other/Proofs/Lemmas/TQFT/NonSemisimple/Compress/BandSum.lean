import Canon.Other.Proofs.Lemmas.Manifold.FramedLinkAlong
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandUnion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySum
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ShrinkOut
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum

/-!
# A band beside another surface

A band surgery on a surface is one on its disjoint union with another surface, the cylinder of the
second part being untouched: the surgered cylinder of the union is the disjoint union of the
surgered cylinder and the identity cylinder.

## Main definitions

* `Canon.DecoratedSurface.BandSurgery.sum`

## Main results

* `Canon.DecoratedSurface.BandSurgery.isDisjointUnion_cylinder_sum`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon.DecoratedSurface.BandSurgery

open EmbeddedRibbonGraph

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)
  (S' : DecoratedSurface r)

/-- The identity cylinder of the second surface, with shrunk collars. -/
abbrev sidePart : Bordism S'.surface S'.surface :=
  (S'.identityBordism.shrinkIn B.shrink_pos).shrinkOut B.shrink_pos

private theorem isOrientationPreserving_tubeSplit :
    IsOrientationPreserving (S.disjointUnion S').identityBordism.orientation
      (S.identityBordism.sum S'.identityBordism).orientation (S.tubeSplit S') :=
  isOrientationPreserving_sumProdMap (isOrientationPreserving_id _)
    (isOrientationPreserving_id _)
    (Diffeomorph.refl (collarModel 2) S.Tube ∞).isLocalDiffeomorph
    (Diffeomorph.refl (collarModel 2) S'.Tube ∞).isLocalDiffeomorph

private theorem tubeSplit_symm_inl (p : S.Tube) :
    (S.tubeSplit S').symm (Sum.inl p) = S.tubeInl S' p :=
  (congrArg (S.tubeSplit S').symm (show Sum.inl p = S.tubeSplit S' (S.tubeInl S' p) from rfl)).trans
    ((S.tubeSplit S').symm_apply_apply _)

/-- A band surgery beside a surface. -/
@[reducible]
def sum : (S.disjointUnion S').BandSurgery where
  band := Sum.inl ∘ B.band
  isAnnularBand := B.isAnnularBand.comp_inl
  range_band := by
    rintro _ ⟨q, rfl⟩ (h | ⟨i, hi⟩)
    · exact B.range_band (mem_range_self q) (Or.inl ((S.mem_range_sumPoint S').1 h))
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      have hi' : Sum.map S.basePoint S'.basePoint i = Sum.inl (B.band q) :=
        (congrArg (Sum.map S.basePoint S'.basePoint) (finSumFinEquiv.symm_apply_apply i)).symm.trans
          hi
      rcases i with i | i
      · exact B.range_band (mem_range_self q) (Or.inr ⟨i, Sum.inl_injective hi'⟩)
      · exact Sum.inr_ne_inl hi'
  tube := S.tubeInl S' ∘ B.tube
  sign := B.sign
  tube_apply p := (congrArg (S.tubeInl S') (B.tube_apply p)).trans rfl
  manifold := B.manifold.sum (B.sidePart S')
  newTube i := Sum.inl ∘ B.newTube i
  glue := Sum.map B.glue id ∘ S.tubeSplit S'
  isSurgery := by
    have h := B.isSurgery.sum_right (U := (S.disjointUnion S').identityBordism)
      (V := S'.identityBordism) (V' := B.sidePart S') (S.tubeSplit S')
      (isOrientationPreserving_tubeSplit (S := S) S')
      (fun _ => Filter.Eventually.of_forall fun p => by rcases p with ⟨x | x, z⟩ <;> rfl)
      (fun _ => Filter.Eventually.of_forall fun p => by rcases p with ⟨x | x, z⟩ <;> rfl)
      (Diffeomorph.refl (collarModel 2) S'.Tube ∞) (isOrientationPreserving_id _)
      (fun x => (Bordism.eventually_halfLineCoord_lt x (show 0 < B.shrink / 8 by
        linarith [B.shrink_pos])).mono fun p hp => congrArg (fun s =>
          S'.identityBordism.inCollar (p.1, s))
            (Manifold.shrinkCoord_of_le B.shrink_pos hp.le).symm)
      (fun x => (Bordism.eventually_halfLineCoord_lt x (show 0 < B.shrink / 8 by
        linarith [B.shrink_pos])).mono fun p hp => congrArg (fun s =>
          S'.identityBordism.outCollar (p.1, s))
            (Manifold.shrinkCoord_of_le B.shrink_pos hp.le).symm)
    have e : (fun _ : Fin 1 => (S.tubeSplit S').symm ∘ Sum.inl ∘ B.tube) =
        fun _ : Fin 1 => S.tubeInl S' ∘ B.tube :=
      funext fun _ => funext fun q => tubeSplit_symm_inl S' (B.tube q)
    exact e ▸ h
  shrink := B.shrink
  shrink_pos := B.shrink_pos
  shrink_le := B.shrink_le
  inCollar_eq := by
    funext ⟨x, z⟩
    rcases x with x | x
    · exact congrArg Sum.inl (congrFun B.inCollar_eq (x, z))
    · rfl
  outCollar_eq := by
    funext ⟨x, z⟩
    rcases x with x | x
    · exact congrArg Sum.inl (congrFun B.outCollar_eq (x, z))
    · rfl

/-- The part of the first surface off its points, inside the union. -/
private def puncturedInl : C(S.Punctured, (S.disjointUnion S').Punctured) :=
  ⟨fun x ↦ ⟨Sum.inl x.1, fun h ↦ x.2 ((S.mem_range_sumPoint S' (x := Sum.inl x.1)).1 h)⟩,
    (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩

/-- The part of the second surface off its points, inside the union. -/
private def puncturedInr : C(S'.Punctured, (S.disjointUnion S').Punctured) :=
  ⟨fun x ↦ ⟨Sum.inr x.1, fun h ↦ x.2 ((S.mem_range_sumPoint S' (x := Sum.inr x.1)).1 h)⟩,
    (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩

private theorem mapsTo_puncturedInl :
    MapsTo (puncturedInl (S := S) S') S.baseSet (S.disjointUnion S').baseSet :=
  fun _ ⟨i, hi⟩ ↦ ⟨finSumFinEquiv (Sum.inl i), (congrArg (Sum.map S.basePoint S'.basePoint)
    (finSumFinEquiv.symm_apply_apply _)).trans (congrArg Sum.inl hi)⟩

private theorem mapsTo_puncturedInr :
    MapsTo (puncturedInr (S := S) S') S'.baseSet (S.disjointUnion S').baseSet :=
  fun _ ⟨i, hi⟩ ↦ ⟨finSumFinEquiv (Sum.inr i), (congrArg (Sum.map S.basePoint S'.basePoint)
    (finSumFinEquiv.symm_apply_apply _)).trans (congrArg Sum.inr hi)⟩

private theorem map_puncturedInl :
    RelativeCohomologyOne.map (puncturedInl S') (mapsTo_puncturedInl S')
      (S.disjointUnion S').omega = S.omega :=
  (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_inl_sum S.omega S'.omega)

private theorem map_puncturedInr :
    RelativeCohomologyOne.map (puncturedInr S') (mapsTo_puncturedInr S')
      (S.disjointUnion S').omega = S'.omega :=
  (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_inr_sum S.omega S'.omega)

/-- The value of the class on the core does not change. -/
theorem toHomologyHom_coreLoop_sum :
    RelativeCohomologyOne.toHomologyHom (S.disjointUnion S').omega
        (loopHomologyClass (B.sum S').coreLoop) =
      RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop) := by
  have e : (B.sum S').coreLoop = (puncturedInl S').comp B.coreLoop :=
    ContinuousMap.ext fun w => Subtype.ext <| by
      obtain ⟨a, rfl⟩ := Circle.exp_surjective w
      rw [← mul_div_cancel₀ a Real.two_pi_pos.ne']
      exact ((B.sum S').coreLoop_exp _).trans (congrArg Sum.inl (B.coreLoop_exp _).symm)
  rw [e, ← singularHomologyMap_loopHomologyClass]
  refine (RelativeCohomologyOne.toHomologyHom_map _ (mapsTo_puncturedInl S') _ _).symm.trans ?_
  rw [map_puncturedInl]

/-- A colour of the degree of the band has that of the band beside the other surface. -/
theorem weightDegree_sum (U : UnrolledWeightModule r)
    (hU : UnrolledWeightModule.weightDegree
      (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) U) :
    UnrolledWeightModule.weightDegree (-RelativeCohomologyOne.toHomologyHom
      (S.disjointUnion S').omega (loopHomologyClass (B.sum S').coreLoop)) U := by
  rw [toHomologyHom_coreLoop_sum]
  exact hU

variable (U : UnrolledWeightModule r)
  (hU : UnrolledWeightModule.weightDegree
    (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) U)

private theorem coreCircle_coreTube_sum :
    coreCircle (B.sum S').coreTube = Sum.inl '' coreCircle B.coreTube :=
  range_comp Sum.inl fun z => B.coreTube (z, 0)

private theorem tubeInl_mem_exterior {p : S.Tube} (hp : p ∈ B.exterior) :
    S.tubeInl S' p ∈ (B.sum S').exterior := fun ⟨z, hz⟩ => hp
  ⟨z, (Sum.inl_injective.prodMap injective_id : Injective (S.tubeInl S')) hz⟩

private theorem tubeInr_mem_exterior (p : S'.Tube) : S.tubeInr S' p ∈ (B.sum S').exterior :=
  fun ⟨_, hz⟩ => Sum.inl_ne_inr (congrArg Prod.fst hz)

private theorem unglue_sum_inl {m : B.manifold.carrier} (hm : m ∈ (coreCircle B.coreTube)ᶜ) :
    (B.sum S').unglue (Sum.inl m) = S.tubeInl S' (B.unglue m) := by
  obtain ⟨hq, hg⟩ := B.glue_unglue hm
  exact (congrArg (B.sum S').unglue (congrArg Sum.inl hg.symm)).trans
    ((B.sum S').unglue_glue (B.tubeInl_mem_exterior S' hq))

private theorem unglue_sum_inr (m : S'.Tube) :
    (B.sum S').unglue (Sum.inr m) = S.tubeInr S' m :=
  (B.sum S').unglue_glue (B.tubeInr_mem_exterior S' m)

private theorem image_graph_sum :
    ((B.sum S').graph U).image =
      Sum.inl '' (B.graph U).image ∪ Sum.inr '' S'.verticalGraph.image := by
  ext q
  rw [(B.sum S').mem_image_graph, coreCircle_coreTube_sum]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨⟨x | x, t⟩, hp, rfl⟩)
    · exact .inl ⟨m, B.mem_image_graph.2 (.inl hm), rfl⟩
    · exact .inl ⟨_, B.mem_image_graph.2 (.inr ⟨(x, t), S.mem_image_verticalGraph.2
        ((S.mem_range_sumPoint S' (x := Sum.inl x)).1
          ((S.disjointUnion S').mem_image_verticalGraph.1 hp)), rfl⟩), rfl⟩
    · exact .inr ⟨(x, t), S'.mem_image_verticalGraph.2
        ((S.mem_range_sumPoint S' (x := Sum.inr x)).1
          ((S.disjointUnion S').mem_image_verticalGraph.1 hp)), rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨p, hp, rfl⟩)
    · rcases B.mem_image_graph.1 hm with hm | ⟨p, hp, rfl⟩
      · exact .inl ⟨m, hm, rfl⟩
      · exact .inr ⟨S.tubeInl S' p, (S.disjointUnion S').mem_image_verticalGraph.2
          ((S.mem_range_sumPoint S' (x := Sum.inl p.1)).2 (S.mem_image_verticalGraph.1 hp)), rfl⟩
    · exact .inr ⟨S.tubeInr S' p, (S.disjointUnion S').mem_image_verticalGraph.2
        ((S.mem_range_sumPoint S' (x := Sum.inr p.1)).2 (S'.mem_image_verticalGraph.1 hp)), rfl⟩

private theorem strandsAlong_graph_sum :
    ((B.sum S').graph U).strandsAlong (collarModel 2) id univ =
      (B.graph U).strandsAlong (collarModel 2)
          (Sum.inl : B.manifold.carrier → (B.sum S').manifold.carrier) univ ∪
        S'.verticalGraph.strandsAlong (collarModel 2)
          (Sum.inr : S'.Tube → (B.sum S').manifold.carrier) univ := by
  let il : B.manifold.carrier → (B.sum S').manifold.carrier := Sum.inl
  let ir : S'.Tube → (B.sum S').manifold.carrier := Sum.inr
  let g : S.Tube ⊕ S'.Tube → (B.sum S').manifold.carrier := Sum.map B.glue id
  have hil : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ il := isLocalDiffeomorph_inl
  have hir : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ ir := isLocalDiffeomorph_inr
  have hgl : ∀ p ∈ B.exterior, MDifferentiableAt (collarModel 2) (collarModel 2) g (Sum.inl p) :=
    fun p hp => ((isLocalDiffeomorph_inl p).of_comp_right (h := g)
      ((B.isLocalDiffeomorphAt_glue hp).comp _ _ (hil _))).mdifferentiableAt (by simp)
  have hgr : ∀ p : S'.Tube, MDifferentiableAt (collarModel 2) (collarModel 2) g (Sum.inr p) :=
    fun p => ((isLocalDiffeomorph_inr p).of_comp_right (h := g)
      (hir p)).mdifferentiableAt (by simp)
  have hvert : ∀ e, ∀ t ∈ S.verticalGraph.domain e, S.verticalGraph.curve e t ∈ B.exterior :=
    fun e t ht => B.mem_exterior_of_mem_points
      (S.mem_image_verticalGraph.1 (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)))
  have hT : ∀ e, ∀ t ∈ (S.disjointUnion S').verticalGraph.domain e,
      (S.disjointUnion S').verticalGraph.curve e t ∈ (univ : Set (S.disjointUnion S').Tube) →
        MDifferentiableAt (collarModel 2) (collarModel 2) (S.tubeSplit S')
            ((S.disjointUnion S').verticalGraph.curve e t) ∧
          MDifferentiableAt (collarModel 2) (collarModel 2) g
            (S.tubeSplit S' ((S.disjointUnion S').verticalGraph.curve e t)) := fun e t ht _ => by
    refine ⟨(S.tubeSplit S').mdifferentiable (by simp) _, ?_⟩
    have hp := (S.mem_range_sumPoint S').1 ((S.disjointUnion S').mem_image_verticalGraph.1
      (Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)))
    revert hp
    rcases (S.disjointUnion S').verticalGraph.curve e t with ⟨x | x, s⟩ <;> intro hp
    · exact hgl (x, s) (B.mem_exterior_of_mem_points hp)
    · exact hgr (x, s)
  rw [(B.sum S').strandsAlong_graph U]
  refine (congrArg₂ (· ∪ ·) ?_ ((strandsAlong_comp_eq_image
    (T := (S.disjointUnion S').verticalGraph) (h := S.tubeSplit S') (g := g) hT).trans ?_)).trans
      (Set.union_assoc _ _ _).symm |>.trans
      (congrArg (· ∪ _) (B.strandsAlong_graph_comp U (g := il)
        (hil.mdifferentiable (by simp))).symm)
  · exact (FramedLink.strandsAlong_toRibbonGraph_of_band (f := il) hil.contMDiff
      Sum.inl_injective (fun p => (bijective_differential (hil p) (by simp)).1)
      (B.coreFramedLink U) ((B.sum S').coreFramedLink U) (Equiv.refl _)
      (fun _ t => tangentMap_comp_at (g := il) (f := B.coreTube ∘ Link.tubeCover) _
        (hil.mdifferentiable (by simp) _)
        (((CircleSurgery.isLocalDiffeomorph_tubeCover _).comp _ _
          ((B.isFramedLinkTubes_coreTube.tube 0).isLocalDiffeomorph _)).mdifferentiableAt
            (by simp))) U).symm
  · rw [S.strandsAlong_tubeSplit S', Set.image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · exact (strandsAlong_comp_eq_image (T := S.verticalGraph)
        (h := (Sum.inl : S.Tube → S.Tube ⊕ S'.Tube)) (g := g) fun e t ht _ =>
          ⟨(isLocalDiffeomorph_inl (I := collarModel 2) (n := ∞) _).mdifferentiableAt (by simp),
            hgl _ (hvert e t ht)⟩).symm
    · exact (strandsAlong_comp_eq_image (T := S'.verticalGraph)
        (h := (Sum.inr : S'.Tube → S.Tube ⊕ S'.Tube)) (g := g) fun e t ht _ =>
          ⟨(isLocalDiffeomorph_inr (I := collarModel 2) (n := ∞) _).mdifferentiableAt (by simp),
            hgr _⟩).symm

/-- The surgered cylinder of the union is that of the band beside the identity cylinder. -/
theorem isDisjointUnion_cylinder_sum :
    DecoratedCobordism.IsDisjointUnion (B.cylinder U hU) S'.identityCylinder
      ((B.sum S').cylinder U (B.weightDegree_sum S' U hU)) := by
  refine ⟨(add_zero _).symm, Diffeomorph.refl (collarModel 2) (B.sum S').manifold.carrier ∞,
    isOrientationPreserving_id _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x)
    · rfl
    · exact congrArg Sum.inr (congrArg (fun s => S'.identityBordism.inCollar (x, s))
        (Manifold.shrinkCoord_zero B.shrink_pos))
  · rintro (x | x)
    · rfl
    · exact congrArg Sum.inr (congrArg (fun s => S'.identityBordism.outCollar (x, s))
        (Manifold.shrinkCoord_zero B.shrink_pos))
  · exact (image_id _).trans (B.image_graph_sum S' U)
  · exact ((B.sum S').couponsAlong_graph U _).trans (((congrArg₂ (· ∪ ·)
      (B.couponsAlong_graph U _) (show S'.verticalGraph.couponsAlong _ = ∅ from
        haveI : IsEmpty (Fin S'.verticalGraph.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
        range_eq_empty _)).trans (empty_union _))).symm
  · exact B.strandsAlong_graph_sum S' U
  · refine ⟨⟨fun p : ↥(B.graph U).imageᶜ => ⟨Sum.inl p.1, fun h => p.2 ?_⟩,
      (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩, ?_, fun _ => rfl, ?_⟩
    · rcases (B.image_graph_sum S' U).le h with ⟨m, hm, e⟩ | ⟨m, -, e⟩
      exacts [Sum.inl_injective e ▸ hm, absurd e Sum.inr_ne_inl]
    · rintro p (⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩) <;>
        [refine Or.inl ⟨Sum.inl (S.basePoint i), ?_, ?_⟩;
          refine Or.inr ⟨Sum.inl (S.basePoint i), ?_, ?_⟩] <;>
        first
          | exact ⟨finSumFinEquiv (Sum.inl i),
              congrArg (Sum.map S.basePoint S'.basePoint) (finSumFinEquiv.symm_apply_apply _)⟩
          | exact congrArg Sum.inl e
    · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans (Eq.trans ?_ (congrArg
        (RelativeCohomologyOne.map (B.projection U) (B.mapsTo_projection U))
        (map_puncturedInl (S := S) S')))
      refine (RelativeCohomologyOne.map_congr
        (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ _).trans
        (RelativeCohomologyOne.map_map (B.projection U) (B.mapsTo_projection U) (puncturedInl S')
          (mapsTo_puncturedInl S') _).symm
      exact congrArg Prod.fst (B.unglue_sum_inl S' (B.notMem_core_of_notMem_image p.2))
  · refine ⟨⟨fun p : ↥S'.verticalGraph.imageᶜ => ⟨Sum.inr p.1, fun h => p.2 ?_⟩,
      (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩, ?_, fun _ => rfl, ?_⟩
    · rcases (B.image_graph_sum S' U).le h with ⟨m, -, e⟩ | ⟨m, hm, e⟩
      exacts [absurd e Sum.inl_ne_inr, Sum.inr_injective e ▸ hm]
    · rintro p (⟨_, ⟨i, rfl⟩, e⟩ | ⟨_, ⟨i, rfl⟩, e⟩) <;>
        [refine Or.inl ⟨Sum.inr (S'.basePoint i), ?_, ?_⟩;
          refine Or.inr ⟨Sum.inr (S'.basePoint i), ?_, ?_⟩] <;>
        first
          | exact ⟨finSumFinEquiv (Sum.inr i),
              congrArg (Sum.map S.basePoint S'.basePoint) (finSumFinEquiv.symm_apply_apply _)⟩
          | exact congrArg Sum.inr ((congrArg _ (congrArg (Prod.mk _)
              (Manifold.shrinkCoord_zero B.shrink_pos))).trans e)
    · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans (Eq.trans ?_ (congrArg
        (RelativeCohomologyOne.map S'.tubeProjection S'.mapsTo_tubeProjection)
        (map_puncturedInr (S := S) S')))
      refine (RelativeCohomologyOne.map_congr
        (ContinuousMap.ext fun p => Subtype.ext ?_) _ _ _).trans
        (RelativeCohomologyOne.map_map S'.tubeProjection S'.mapsTo_tubeProjection (puncturedInr S')
          (mapsTo_puncturedInr S') _).symm
      exact congrArg Prod.fst (B.unglue_sum_inr S' p.1)

end Canon.DecoratedSurface.BandSurgery

end
