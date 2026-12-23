import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.PlanarVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SubstitutionBeside
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Moves
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Region
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.TransportInSpace

/-!
# Substitution in the nest

Two cobordisms that lie in space over the regions of the two nestings and, moved onto the nest,
show diagrams of one value in one cube and agree off it act alike beside identities.

## Main results

* `Canon.RoundPants.exists_lift_chart`: a chart of space as a chart of a manifold embedded there.
* `Canon.RoundPants.vector_eq_of_nest`
-/

noncomputable section

open Set Metric Function Module
open scoped Manifold ContDiff

namespace Canon.RoundPants

open DecoratedCobordism DecoratedSurface Canon.Manifold
open Skein (IsPositiveEmbedding SpacePicture RibbonPicture closedBox columnBox ShowsInCube
  IsDrawing)


private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The region of the left nesting. -/
def leftRegion : RoundRegion where
  numHoles := 3
  centre := 0
  radius := 4
  holeCentre i := planePoint (leftCentres i) 0
  holeRadius _ := 1 / 4
  radius_pos := by norm_num
  holeRadius_pos _ := by norm_num
  inside i := by
    rw [dist_zero_right, norm_planePoint_zero]
    fin_cases i <;> norm_num [leftCentres]
  apart i j h := by
    rw [dist_eq_norm, planePoint_zero_sub, norm_planePoint_zero]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [leftCentres]

/-- A positive chart of space that goes into the image of a compact manifold embedded positively
in space is a positive chart of it. -/
theorem exists_lift_chart {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Z]
    [IsManifold (collarModel 2) ∞ Z] [CompactSpace Z] {o : ManifoldOrientation (collarModel 2) Z}
    {k : Z → E3} (hk : ContMDiff (collarModel 2) (𝓡 3) ∞ k) (hki : Injective k)
    (hkd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) k x))
    (hko : IsOrientationPreserving o (standardOrientation 3) k)
    {φ : E3 → E3} (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hm : range φ ⊆ range k) :
    ∃ φ₀ : E3 → Z, IsPositiveEmbedding o φ₀ ∧ ∀ z, k (φ₀ z) = φ z := by
  choose φ₀ hφ₀ using fun z ↦ hm (mem_range_self z)
  have hv : k ∘ φ₀ = φ := funext hφ₀
  have hbij : ∀ x, Bijective (mfderiv (collarModel 2) (𝓡 3) k x) := fun x ↦
    ⟨hkd x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential (collarModel 2) (𝓡 3) k x).toLinearMap) (by simp)).1 (hkd x)⟩
  have hc : ContMDiff (𝓡 3) (collarModel 2) ∞ φ₀ := contMDiff_of_comp_bijective_mfderiv hk hbij
    ((hk.continuous.isClosedEmbedding hki).isEmbedding.continuous_iff.2
      (hv.symm ▸ hφ.2.1.continuous)) (hv.symm ▸ hφ.2.1)
  refine ⟨φ₀, Skein.isPositiveEmbedding_of_isOrientationPreserving hc
    (fun a b h ↦ hφ.1.injective (by rw [← hφ₀, ← hφ₀, h])) fun z ↦ ?_, hφ₀⟩
  refine PreservesOrientationAt.of_comp_left (g := k) (o'' := standardOrientation 3)
    (hko _) ?_ (hk.mdifferentiableAt (by simp)) (hc.mdifferentiable (by simp) z)
  rw [hv]
  exact hφ.isOrientationPreserving z

/-- In space the left move brings the faces of its nesting to the faces of the nest. -/
theorem leftMove_symm_inFace (q : (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) :
    leftMove.symm (nestDomain.val (nestBordism.inFace q)) =
      planePoint (leftCentres (nestHole q).1) 0 + (1 / 4 : ℝ) • ((nestHole q).2 : E3) := by
  have hn : ‖(1 / 4 : ℝ) • ((nestHole q).2 : E3)‖ = 1 / 4 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (nestHole q).2.2]
    norm_num
  refine leftMove.injective ((leftMove.apply_symm_apply _).trans ?_)
  show _ = leftMove _
  rw [val_nestBordism_inFace, leftMove_centre_add _ (hn.trans_le (by norm_num)), hn,
    nestScale_of_le (by norm_num), smul_smul]
  norm_num

/-- In space the left move brings the large sphere of its nesting to that of the nest. -/
theorem leftMove_symm_outFace (y : UnitSphere 2) :
    leftMove.symm (nestDomain.val (nestBordism.outFace y)) = (4 : ℝ) • (y : E3) := by
  have hn : ‖(4 : ℝ) • (y : E3)‖ = 4 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2]
    norm_num
  refine leftMove.injective ((leftMove.apply_symm_apply _).trans ?_)
  show _ = leftMove _
  rw [val_nestBordism_outFace, leftMove_of_far (by rw [hn]; norm_num), hn,
    outerScale_of_ge (by norm_num), smul_smul]
  norm_num

variable {r : ℕ} [r.AtLeastTwo] {Q : StatePairing r} {k l p n : ℤ}

/-- The three incoming spheres. -/
abbrev threeSpheres (k l p : ℤ) (r : ℕ) [r.AtLeastTwo] : DecoratedSurface r :=
  DecoratedSurface.disjointUnion
    (DecoratedSurface.disjointUnion (gradingSphere r k) (gradingSphere r l)) (gradingSphere r p)

/-- A cobordism that lies in space over a set which a positive move takes onto the nest, its
faces to the faces, is diffeomorphic over space to the nest. -/
theorem exists_diffeomorph_nest (move : E3 ≃ₘ[ℝ] E3)
    (hmo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) move)
    {N : DecoratedCobordism (threeSpheres k l p r) (gradingSphere r n)} {g : N.Carrier → E3}
    {D : Set E3}
    (hg : N.IsPlanarIn D g) (hD : move '' D = nestDomain.carrier)
    (hi : ∀ q, move (g (N.bordism.inFace q)) = nestDomain.val (nestBordism.inFace q))
    (ho : ∀ y, move (g (N.bordism.outFace y)) = nestDomain.val (nestBordism.outFace y)) :
    ∃ ψ : N.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ nestBordism.carrier,
      IsOrientationPreserving N.bordism.orientation nestBordism.orientation ψ ∧
      (∀ x, ψ (N.bordism.inFace x) = nestBordism.inFace x) ∧
      (∀ y, ψ (N.bordism.outFace y) = nestBordism.outFace y) ∧
      ∀ x, nestDomain.val (ψ x) = move (g x) := by
  obtain ⟨hg₁, hg₂, hg₃, hg₄, hg₅, -⟩ := hg
  have hcomp : ∀ x, differential (collarModel 2) (𝓡 3) (move ∘ g) x =
      (differential (𝓡 3) (𝓡 3) move (g x)).comp (differential (collarModel 2) (𝓡 3) g x) :=
    fun x ↦ mfderiv_comp x (move.mdifferentiable (by simp) _)
      (hg₁.mdifferentiable (by simp) x)
  refine exists_diffeomorph_inSpace N nestBordism (g := move ∘ g) (k := nestDomain.val)
    (move.contMDiff.comp hg₁) (move.injective.comp hg₂) (fun x ↦ ?_)
    (hmo.comp hg₄ (move.mdifferentiable (by simp)) (hg₁.mdifferentiable (by simp)))
    nestDomain.contMDiff_val nestDomain.val_injective
    (fun x ↦ (nestDomain.bijective_differential_val x).1)
    nestDomain.isOrientationPreserving_val ?_ hi ho
  · rw [hcomp]
    exact ((move.mfderivToContinuousLinearEquiv (by simp) (g x)).injective).comp (hg₃ x)
  · rw [range_comp, hg₅, hD, nestDomain.range_val]

/-- A move that multiplies the height by positive factors keeps the upper half. -/
theorem symm_pos_iff {move : E3 ≃ₘ[ℝ] E3}
    (h : ∀ v : E3, ∃ a : ℝ, 0 < a ∧ move v 1 = a * v 1 ∧ move v 2 = a * v 2) (v : E3) :
    0 < move.symm v 2 ↔ 0 < v 2 := by
  obtain ⟨a, ha, -, e⟩ := h (move.symm v)
  rw [move.apply_symm_apply] at e
  rw [e]
  exact (mul_pos_iff_of_pos_left ha).symm

/-- The nest read in space before the left move. -/
def leftPullback (z : nestDomain.Space) : E3 := leftMove.symm (nestDomain.val z)

/-- Before the left move the boundary of the nest is off the open region. -/
theorem leftPullback_notMem_inner {x : nestDomain.Space}
    (hx : x ∈ (collarModel 2).boundary nestBordism.carrier) :
    leftPullback x ∉ leftRegion.inner := by
  have hnorm : ∀ v : UnitSphere 2, ‖(v : E3)‖ = 1 := fun v ↦ mem_sphere_zero_iff_norm.1 v.2
  intro h
  rw [nestBordism.boundary_eq] at hx
  rcases hx with ⟨⟨q, u⟩, rfl : u = 0, rfl⟩ | ⟨⟨y, u⟩, rfl : u = 0, rfl⟩
  · have h' := (leftRegion.mem_inner.1 h).2 (nestHole q).1
    rw [show leftPullback (nestBordism.inCollar (q, 0)) = _ from leftMove_symm_inFace q] at h'
    simp [leftRegion, dist_eq_norm, norm_smul, hnorm] at h'
  · have h' := (leftRegion.mem_inner.1 h).1
    rw [show leftPullback (nestBordism.outCollar (y, 0)) = _ from leftMove_symm_outFace y] at h'
    simp [leftRegion, norm_smul, hnorm] at h'

/-- The base points of the three spheres lie below the plane. -/
theorem leftPullback_inFace_basePoint (i) :
    leftPullback (nestBordism.inFace (DecoratedSurface.basePoint (threeSpheres k l p r) i)) 2 <
      0 := by
  refine (congrArg (fun v : E3 ↦ v 2) (leftMove_symm_inFace _)).trans_lt ?_
  have hsouth : (nestHole (DecoratedSurface.basePoint (threeSpheres k l p r) i)).2 =
      SphereCurves.southPole := by
    show (nestHole (Sum.map _ _ (finSumFinEquiv.symm i))).2 = _
    rcases finSumFinEquiv.symm i with a | a
    · show (nestHole (Sum.inl (Sum.map _ _ (finSumFinEquiv.symm a)))).2 = _
      rcases finSumFinEquiv.symm a with b | b <;> rfl
    · rfl
  rw [hsouth]
  simp [planePoint, SphereCurves.southPole]

variable {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Z]
  [IsManifold (collarModel 2) ∞ Z] {o : ManifoldOrientation (collarModel 2) Z} {g : Z → E3}
  (hg : ContMDiff (collarModel 2) (𝓡 3) ∞ g) (hgi : Injective g)
  (hgd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) g x))

include hgi hgd

include hg in
/-- A graph of a manifold in space shows the diagram that its image in space shows. -/
theorem showsInCube_of_space
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) Z}
    {φ : E3 → E3} {φ₀ : E3 → Z} (hφ₀ : IsPositiveEmbedding o φ₀)
    (hval : ∀ z, g (φ₀ z) = φ z)
    {F : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hF : ((RibbonPicture.ofGraph G).map g : SpacePicture _ _) = F)
    (hres : F.restrict (φ '' columnBox (-(1 + δ)) (1 + δ)) = P.map φ)
    (hdr : IsDrawing (P.restrict closedBox) d)
    (hbel : Skein.IsStraightRow P s x (-(1 + δ)) (-1))
    (habv : Skein.IsStraightRow P t x' 1 (1 + δ)) :
    ShowsInCube φ₀ G d δ x x' P := by
  have hG : RibbonPicture.ofGraph (G.map hg hgi hgd) = F := (G.ofGraph_map _ _ _).trans hF
  refine ShowsInCube.of_map (G := G.map hg hgi hgd) (j := g) ?_ hφ₀.1.injective
    (hφ₀.2.1.mdifferentiable (by simp)) hgi (hg.mdifferentiable (by simp)) hgd (subset_univ _)
    ((hF.trans hG.symm).trans ?_)
  · rw [show g ∘ φ₀ = φ from funext hval]
    exact ⟨by rw [hG, hres], hdr, hbel, habv⟩
  · exact Prod.ext
      (Set.ext fun e ↦ ⟨fun he ↦ ⟨he, mem_univ _⟩, And.left⟩)
      (Set.ext fun c ↦ ⟨fun hc ↦ ⟨hc, ⟨0, left_mem_Icc.2 zero_le_one⟩, mem_univ _⟩, And.left⟩)

/-- Pictures in a manifold in space agree off a set when their images in space do. -/
theorem restrict_eq_of_space
    {G G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) Z}
    {F F' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hF : ((RibbonPicture.ofGraph G).map g : SpacePicture _ _) = F)
    (hF' : ((RibbonPicture.ofGraph G').map g : SpacePicture _ _) = F')
    {s : Set E3} (h : F.restrict sᶜ = F'.restrict sᶜ) :
    ((RibbonPicture.ofGraph G').map (Diffeomorph.refl (collarModel 2) Z ∞) :
        RibbonPicture _ _ (collarModel 2) Z).restrict (g ⁻¹' s)ᶜ =
      (RibbonPicture.ofGraph G).restrict (g ⁻¹' s)ᶜ := by
  rw [show ((RibbonPicture.ofGraph G').map
      (Diffeomorph.refl (collarModel 2) Z ∞) :
      RibbonPicture _ _ (collarModel 2) Z) = RibbonPicture.ofGraph G' by
    refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.map, RibbonPicture.ribbons,
      RibbonPicture.coupons, tangentMap_id, Skein.RibbonPoint.framed,
      Skein.RibbonPoint.direction, Skein.RibbonPoint.colour]]
  refine RibbonPicture.eq_of_map_eq (J := 𝓡 3) hgi.injOn (fun z _ ↦ hgd z) (subset_univ _)
    (subset_univ _) (fun e he ↦ RibbonPicture.proj_direction_ofGraph _ e he.1)
    (fun e he ↦ RibbonPicture.proj_direction_ofGraph _ e he.1) ?_
  rw [← preimage_compl, ← RibbonPicture.restrict_map, ← RibbonPicture.restrict_map, hF, hF', h]

omit hgi hgd

/-- Moved onto the nest the second cobordism is a variation of the first in the cube. -/
theorem isVariation_transports
    {R R' : DecoratedCobordism (threeSpheres k l p r) (gradingSphere r n)} {ι : R.Carrier → E3}
    {ι' : R'.Carrier → E3} (hι : R.IsPlanarIn leftRegion.closed ι) {D : Set E3}
    (hι' : R'.IsPlanarIn D ι') (hw : R.weight = R'.weight)
    (hcolour : ∀ e, Nontrivial (R.graph.strandColour e).obj)
    (ψ₀ : R.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ nestBordism.carrier)
    (o₀ : IsOrientationPreserving R.bordism.orientation nestBordism.orientation ψ₀)
    (i₀ : ∀ x, ψ₀ (R.bordism.inFace x) = nestBordism.inFace x)
    (u₀ : ∀ y, ψ₀ (R.bordism.outFace y) = nestBordism.outFace y)
    (c₀ : ∀ x, nestDomain.val (ψ₀ x) = leftMove (ι x))
    (ψ₁ : R'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ nestBordism.carrier)
    (o₁ : IsOrientationPreserving R'.bordism.orientation nestBordism.orientation ψ₁)
    (i₁ : ∀ x, ψ₁ (R'.bordism.inFace x) = nestBordism.inFace x)
    (u₁ : ∀ y, ψ₁ (R'.bordism.outFace y) = nestBordism.outFace y)
    (c₁ : ∀ x, nestDomain.val (ψ₁ x) = rightMove (ι' x))
    {φ : E3 → E3} {φ₀ : E3 → nestDomain.Space}
    (hφ₀ : IsPositiveEmbedding nestDomain.orientation φ₀)
    (hval : ∀ z, nestDomain.val (φ₀ z) = φ z) (hz : ∀ w ∈ closedBox, 0 < φ w 2)
    {F F' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hpic₀ : ((RibbonPicture.ofGraph (mapGraph ψ₀)).map nestDomain.val : SpacePicture _ _) = F)
    (hpic₁ : ((RibbonPicture.ofGraph (mapGraph ψ₁)).map nestDomain.val : SpacePicture _ _) = F')
    (hoff : F.restrict (φ '' closedBox)ᶜ = F'.restrict (φ '' closedBox)ᶜ)
    (hcoupons : ∀ c ∈ F.coupons, ∀ q, c.1 q ∈ φ '' closedBox) :
    (transportAlong ψ₀ o₀ i₀ u₀).IsVariation (transportAlong ψ₁ o₁ i₁ u₁)
      (Diffeomorph.refl (collarModel 2) nestDomain.Space ∞) (φ₀ '' closedBox) := by
  have hv : ContMDiff (collarModel 2) (𝓡 3) ∞ nestDomain.val := nestDomain.contMDiff_val
  have hvd := fun x ↦ (nestDomain.bijective_differential_val x).1
  have hd : ∀ x, differential (collarModel 2) (𝓡 3) leftPullback x =
      (differential (𝓡 3) (𝓡 3) leftMove.symm (nestDomain.val x)).comp
        (differential (collarModel 2) (𝓡 3) nestDomain.val x) := fun x ↦
    mfderiv_comp x (leftMove.symm.mdifferentiable (by simp) _) (hv.mdifferentiable (by simp) x)
  have hι₀ : (transportAlong ψ₀ o₀ i₀ u₀).IsPlanarIn leftRegion.closed leftPullback :=
    hι.transportAlong ψ₀ o₀ i₀ u₀ (leftMove.symm.contMDiff.comp hv)
      (leftMove.symm.injective.comp nestDomain.val_injective)
      (fun x ↦ by
        rw [hd]
        exact ((leftMove.symm.mfderivToContinuousLinearEquiv (by simp)
          (nestDomain.val x)).injective).comp (hvd x))
      (isOrientationPreserving_leftMove.symm_diffeomorph.comp
        nestDomain.isOrientationPreserving_val
        (leftMove.symm.mdifferentiable (by simp)) (hv.mdifferentiable (by simp)))
      fun x ↦ (congrArg leftMove.symm (c₀ x)).trans (leftMove.symm_apply_apply _)
  have hbox : nestDomain.val ⁻¹' (φ '' closedBox) = φ₀ '' closedBox := by
    rw [← show nestDomain.val ∘ φ₀ = φ from funext hval, image_comp,
      nestDomain.val_injective.preimage_image]
  have hbase : ∀ x ∈ (transportAlong ψ₀ o₀ i₀ u₀).basePoints, leftPullback x 2 < 0 := by
    rintro x (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact leftPullback_inFace_basePoint i
    · refine (congrArg (fun v : E3 ↦ v 2) (leftMove_symm_outFace _)).trans_lt ?_
      show ((4 : ℝ) • (SphereCurves.southPole : E3)) 2 < 0
      simp [SphereCurves.southPole]
  have hcol : ∀ e g g', UnrolledWeightModule.weightDegree g
        ((transportAlong ψ₀ o₀ i₀ u₀).graph.strandColour e) →
      UnrolledWeightModule.weightDegree g'
        ((transportAlong ψ₀ o₀ i₀ u₀).graph.strandColour e) → g = g' := by
    intro e g g' h h'
    have : Nontrivial ((transportAlong ψ₀ o₀ i₀ u₀).graph.strandColour e).obj := by
      rcases e with i | i
      exacts [hcolour (.inl i), hcolour (.inr i)]
    exact UnrolledWeightModule.weightDegree_inj
      (X := (transportAlong ψ₀ o₀ i₀ u₀).graph.strandColour e) h h'
  have hin : ∀ q, Diffeomorph.refl (collarModel 2) nestDomain.Space ∞
      ((transportAlong ψ₁ o₁ i₁ u₁).bordism.inCollar q) =
        (transportAlong ψ₀ o₀ i₀ u₀).bordism.inCollar q := fun _ ↦ rfl
  have hout : ∀ q, Diffeomorph.refl (collarModel 2) nestDomain.Space ∞
      ((transportAlong ψ₁ o₁ i₁ u₁).bordism.outCollar q) =
        (transportAlong ψ₀ o₀ i₀ u₀).bordism.outCollar q := fun _ ↦ rfl
  have hid : IsOrientationPreserving (transportAlong ψ₁ o₁ i₁ u₁).bordism.orientation
      (transportAlong ψ₀ o₀ i₀ u₀).bordism.orientation
      (Diffeomorph.refl (collarModel 2) nestDomain.Space ∞) := isOrientationPreserving_id _
  have hwt : (transportAlong ψ₁ o₁ i₁ u₁).weight = (transportAlong ψ₀ o₀ i₀ u₀).weight := hw.symm
  have hup : ∀ w ∈ closedBox, 0 ≤ leftPullback (φ₀ w) 2 := fun w hw' ↦
    ((symm_pos_iff exists_pos_leftMove _).2 ((hval w).symm ▸ hz w hw')).le
  refine @IsPlanarIn.isVariation_of_picture _ _ _ _ (transportAlong ψ₀ o₀ i₀ u₀)
    (transportAlong ψ₁ o₁ i₁ u₁) leftRegion leftPullback hι₀
    (fun x hx ↦ leftPullback_notMem_inner hx) rfl (fun _ ↦ rfl) hbase hcol
    (Diffeomorph.refl (collarModel 2) nestDomain.Space ∞) hid hwt hin hout φ₀ hφ₀ hup ?_ ?_ ?_
  · rw [← hbox]
    exact restrict_eq_of_space nestDomain.val_injective hvd hpic₀ hpic₁ hoff
  · intro c q hq
    rw [← hbox]
    exact hcoupons (nestDomain.val ∘ fun u : Icc (0 : ℝ × ℝ) 1 ↦ (mapGraph ψ₀).coupon c u, _)
      ((congrArg RibbonPicture.coupons hpic₀).subset ⟨_, ⟨c, rfl⟩, rfl⟩) ⟨q, hq⟩
  · intro a b γ ha hb h
    refine pathValue_transportAlong_eq_zero ψ₁ o₁ i₁ u₁ (s := {x | ι' x 2 ≤ 0})
      hι'.2.2.2.2.2.2.2 γ ha hb fun t ↦ ?_
    show ι' (ψ₁.symm (γ t).1) 2 ≤ 0
    have e := (congrArg rightMove.symm (c₁ (ψ₁.symm (γ t).1))).trans
      (rightMove.symm_apply_apply _)
    rw [ψ₁.apply_symm_apply] at e
    rw [← e, ← not_lt, symm_pos_iff exists_pos_rightMove, ← symm_pos_iff exists_pos_leftMove,
      not_lt]
    exact h t

/-- Cobordisms over the regions of the two nestings, which moved onto the nest show in one cube
of the upper half diagrams of one value and agree off it, give one vector beside identities. -/
theorem vector_eq_of_nest (hr : ¬ 4 ∣ r) (hQ : IsStatePairing Q) {B : DecoratedSurface r}
    {R R' : DecoratedCobordism (threeSpheres k l p r) (gradingSphere r n)} {ι : R.Carrier → E3}
    {ι' : R'.Carrier → E3}
    (hι : R.IsPlanarIn leftRegion.closed ι)
    (hι' : R'.IsPlanarIn (closedBall 0 4 \ ⋃ i, ball (planePoint (rightCentres i) 0) (1 / 4)) ι')
    (hw : R.weight = R'.weight) (hcolour : ∀ e, Nontrivial (R.graph.strandColour e).obj)
    (hin : ∀ q, leftMove (ι (R.bordism.inFace q)) = nestDomain.val (nestBordism.inFace q))
    (hout : ∀ y, leftMove (ι (R.bordism.outFace y)) = nestDomain.val (nestBordism.outFace y))
    (hin' : ∀ q, rightMove (ι' (R'.bordism.inFace q)) = nestDomain.val (nestBordism.inFace q))
    (hout' : ∀ y, rightMove (ι' (R'.bordism.outFace y)) = nestDomain.val (nestBordism.outFace y))
    (hR : R.HasAdaptedCollar ∧ R.HasAdaptedInCollar)
    (hR' : R'.HasAdaptedCollar ∧ R'.HasAdaptedInCollar)
    (hcollar : ∀ y z', ∃ z, leftMove (ι (R.bordism.outCollar (y, z))) =
        nestDomain.val (nestBordism.outCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (leftMove ∘ ι) (R.bordism.outCollar (y, z))
            (differential (collarModel 2) (collarModel 2) R.bordism.outCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.outCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.outCollar (y, z')
              (v, a • w)))
    (hinCollar : ∀ y z', ∃ z, leftMove (ι (R.bordism.inCollar (y, z))) =
        nestDomain.val (nestBordism.inCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (leftMove ∘ ι) (R.bordism.inCollar (y, z))
            (differential (collarModel 2) (collarModel 2) R.bordism.inCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.inCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.inCollar (y, z')
              (v, a • w)))
    (hcollar' : ∀ y z', ∃ z, rightMove (ι' (R'.bordism.outCollar (y, z))) =
        nestDomain.val (nestBordism.outCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (rightMove ∘ ι') (R'.bordism.outCollar (y, z))
            (differential (collarModel 2) (collarModel 2) R'.bordism.outCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.outCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.outCollar (y, z')
              (v, a • w)))
    (hinCollar' : ∀ y z', ∃ z, rightMove (ι' (R'.bordism.inCollar (y, z))) =
        nestDomain.val (nestBordism.inCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (rightMove ∘ ι') (R'.bordism.inCollar (y, z))
            (differential (collarModel 2) (collarModel 2) R'.bordism.inCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.inCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.inCollar (y, z')
              (v, a • w)))
    {φ : E3 → E3} (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hm : range φ ⊆ nestDomain.carrier) (hz : ∀ w ∈ closedBox, 0 < φ w 2)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d d' : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    (hd : d.eval id (fun _ _ f ↦ f) = d'.eval id (fun _ _ f ↦ f))
    (hP : ∃ e ∈ s ++ t, CategoryTheory.Projective e.1)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P P' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP₀ : IsDrawing (P.restrict closedBox) d ∧ Skein.IsStraightRow P s x (-(1 + δ)) (-1) ∧
      Skein.IsStraightRow P t x' 1 (1 + δ) ∧
      (((RibbonPicture.ofGraph R.graph).map (leftMove ∘ ι) :
        SpacePicture _ _).restrict (φ '' columnBox (-(1 + δ)) (1 + δ))) = P.map φ)
    (hP₁ : IsDrawing (P'.restrict closedBox) d' ∧ Skein.IsStraightRow P' s x (-(1 + δ)) (-1) ∧
      Skein.IsStraightRow P' t x' 1 (1 + δ) ∧
      (((RibbonPicture.ofGraph R'.graph).map (rightMove ∘ ι') :
        SpacePicture _ _).restrict (φ '' columnBox (-(1 + δ)) (1 + δ))) = P'.map φ)
    (hoff : ((RibbonPicture.ofGraph R.graph).map (leftMove ∘ ι) :
        SpacePicture _ _).restrict (φ '' closedBox)ᶜ =
      ((RibbonPicture.ofGraph R'.graph).map (rightMove ∘ ι') :
        SpacePicture _ _).restrict (φ '' closedBox)ᶜ)
    (hcoupons : ∀ c ∈ ((RibbonPicture.ofGraph R.graph).map (leftMove ∘ ι) :
        SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).coupons,
      ∀ q, c.1 q ∈ φ '' closedBox)
    {K K' : DecoratedCobordism (threeSpheres k l p r) (gradingSphere r n)}
    (hK : K.IsDiffeomorphic R)
    (hK' : K'.IsDiffeomorphic R')
    {W : DecoratedCobordism (DecoratedSurface.empty r) (B.disjointUnion (threeSpheres k l p r))}
    {X X'}
    (hX : IsComposite W (B.identityCylinder.disjointSum K) X)
    (hX' : IsComposite W (B.identityCylinder.disjointSum K') X') :
    universalSpace.vector (Q (B.disjointUnion (gradingSphere r n))) X =
      universalSpace.vector (Q (B.disjointUnion (gradingSphere r n))) X' := by
  have hv : ContMDiff (collarModel 2) (𝓡 3) ∞ nestDomain.val := nestDomain.contMDiff_val
  have hvd := fun x ↦ (nestDomain.bijective_differential_val x).1
  obtain ⟨ψ₀, o₀, i₀, u₀, c₀⟩ := exists_diffeomorph_nest leftMove
    isOrientationPreserving_leftMove hι image_leftMove hin hout
  obtain ⟨ψ₁, o₁, i₁, u₁, c₁⟩ := exists_diffeomorph_nest rightMove
    isOrientationPreserving_rightMove hι' image_rightMove hin' hout'
  obtain ⟨φ₀, hφ₀, hval⟩ := exists_lift_chart hv nestDomain.val_injective hvd
    nestDomain.isOrientationPreserving_val hφ (hm.trans nestDomain.range_val.ge)
  have hpic₀ : ((RibbonPicture.ofGraph (mapGraph ψ₀)).map nestDomain.val : SpacePicture _ _) =
      (RibbonPicture.ofGraph R.graph).map (leftMove ∘ ι) :=
    (congrArg (RibbonPicture.map nestDomain.val) (ofGraph_transportAlong ψ₀ o₀ i₀ u₀)).trans
      ((RibbonPicture.map_map _ (ψ₀.mdifferentiable (by simp))
        (hv.mdifferentiable (by simp))).trans
          (congrArg (fun g ↦ (RibbonPicture.ofGraph R.graph).map g) (funext c₀)))
  have hpic₁ : ((RibbonPicture.ofGraph (mapGraph ψ₁)).map nestDomain.val : SpacePicture _ _) =
      (RibbonPicture.ofGraph R'.graph).map (rightMove ∘ ι') :=
    (congrArg (RibbonPicture.map nestDomain.val) (ofGraph_transportAlong ψ₁ o₁ i₁ u₁)).trans
      ((RibbonPicture.map_map _ (ψ₁.mdifferentiable (by simp))
        (hv.mdifferentiable (by simp))).trans
          (congrArg (fun g ↦ (RibbonPicture.ofGraph R'.graph).map g) (funext c₁)))
  have hvar := isVariation_transports hι hι' hw hcolour ψ₀ o₀ i₀ u₀ c₀ ψ₁ o₁ i₁ u₁ c₁
    hφ₀ hval hz hpic₀ hpic₁ hoff hcoupons
  exact hQ.vector_eq_of_showsInCube hr hφ₀ hvar
    (showsInCube_of_space hv nestDomain.val_injective hvd hφ₀ hval hpic₀ hP₀.2.2.2 hP₀.1 hP₀.2.1
      hP₀.2.2.1)
    (showsInCube_of_space hv nestDomain.val_injective hvd hφ₀ hval hpic₁ hP₁.2.2.2 hP₁.1 hP₁.2.1
      hP₁.2.2.1) hδ hP hd
    (hasAdaptedCollar_transportAlong ψ₀ o₀ i₀ u₀ hR.1 (hv.mdifferentiable (by simp))
      nestDomain.val_injective hvd c₀ hcollar)
    (hasAdaptedInCollar_transportAlong ψ₀ o₀ i₀ u₀ hR.2 (hv.mdifferentiable (by simp))
      nestDomain.val_injective hvd c₀ hinCollar)
    (hasAdaptedCollar_transportAlong ψ₁ o₁ i₁ u₁ hR'.1 (hv.mdifferentiable (by simp))
      nestDomain.val_injective hvd c₁ hcollar')
    (hasAdaptedInCollar_transportAlong ψ₁ o₁ i₁ u₁ hR'.2 (hv.mdifferentiable (by simp))
      nestDomain.val_injective hvd c₁ hinCollar')
    (hK.trans (isDiffeomorphic_transportAlong ψ₀ o₀ i₀ u₀))
    (hK'.trans (isDiffeomorphic_transportAlong ψ₁ o₁ i₁ u₁)) hX hX'

end Canon.RoundPants
