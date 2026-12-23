import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Substitution
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitDrawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitSpace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsVector
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RightUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallUnique

/-!
# A ball in the right hole of pants

Pants with a ball in the right hole act on every state as the identity of the sphere in the left
hole: they are diffeomorphic to a cobordism that lies in space over the shell and differs there
from the cylinder of the sphere inside one cube, where the two show diagrams of one value.

## Main results

* `Canon.IsStatePairing.vector_eq_of_pants_unit`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface Canon.Manifold
open Skein (RibbonPicture SpacePicture closedBox)
open RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- The moved cylinder as a map of the carrier into space. -/
private def cylinderSpace (p : UnitSphere 2 × Icc (0 : ℝ) 1) : E3 := cylinderMove (shellMap 0 p)

private theorem cylinderSpace_regular (l : ℤ) :
    ContMDiff (collarModel 2) (𝓡 3) ∞
        (fun p : (gradingSphere r l).identityCylinder.Carrier ↦ cylinderSpace p) ∧
      Injective (fun p : (gradingSphere r l).identityCylinder.Carrier ↦ cylinderSpace p) ∧
      (∀ p : (gradingSphere r l).identityCylinder.Carrier, Injective (differential (collarModel 2)
        (𝓡 3) (fun p : (gradingSphere r l).identityCylinder.Carrier ↦ cylinderSpace p) p)) ∧
      IsOrientationPreserving (gradingSphere r l).identityCylinder.bordism.orientation
        (standardOrientation 3)
        (fun p : (gradingSphere r l).identityCylinder.Carrier ↦ cylinderSpace p) ∧
      range (fun p : (gradingSphere r l).identityCylinder.Carrier ↦ cylinderSpace p) =
        cylinderMove '' shellSet 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := (isHolePiece_shell (r := r) l 0).planar
  refine ⟨cylinderMove.contMDiff.comp h₁, cylinderMove.injective.comp h₂, fun p ↦ ?_,
    isOrientationPreserving_cylinderMove.comp h₄ (cylinderMove.mdifferentiable (by simp))
      (h₁.mdifferentiable (by simp)), (range_comp _ _).trans (congrArg (cylinderMove '' ·) h₅)⟩
  have e : differential (collarModel 2) (𝓡 3)
      (fun p : (gradingSphere r l).identityCylinder.Carrier ↦ cylinderSpace p) p =
      (differential (𝓡 3) (𝓡 3) cylinderMove (shellMap 0 p)).comp
        (differential (collarModel 2) (𝓡 3)
          (fun q : (gradingSphere r l).identityCylinder.Carrier ↦ shellMap 0 q) p) :=
    mfderiv_comp p (cylinderMove.mdifferentiable (by simp) _) (h₁.mdifferentiable (by simp) p)
  rw [e]
  exact ((cylinderMove.mfderivToContinuousLinearEquiv (by simp) (shellMap 0 p)).injective).comp
    (h₃ p)

/-- Maps of collars that agree in space agree there to first order. -/
private theorem exists_speed_of_eq {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W']
    {g : W → E3} {k : W' → E3}
    {c : UnitSphere 2 × EuclideanHalfSpace 1 → W} {c' : UnitSphere 2 × EuclideanHalfSpace 1 → W'}
    (hg : MDifferentiable (collarModel 2) (𝓡 3) g) (hk : MDifferentiable (collarModel 2) (𝓡 3) k)
    (hc : MDifferentiable (collarModel 2) (collarModel 2) c)
    (hc' : MDifferentiable (collarModel 2) (collarModel 2) c') (h : ∀ q, g (c q) = k (c' q))
    (y : UnitSphere 2) (z' : EuclideanHalfSpace 1) :
    ∃ z, g (c (y, z)) = k (c' (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) g (c (y, z))
            (differential (collarModel 2) (collarModel 2) c (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) k (c' (y, z'))
            (differential (collarModel 2) (collarModel 2) c' (y, z') (v, a • w)) := by
  refine ⟨z', h _, 1, one_pos, fun v w ↦ ?_⟩
  have e₁ := differential_comp (f := c) (x := (y, z')) (hg _) (hc _)
  have e₂ := differential_comp (f := c') (x := (y, z')) (hk _) (hc' _)
  rw [show k ∘ c' = g ∘ c from funext fun q ↦ (h q).symm, e₁] at e₂
  rw [one_smul]
  exact DFunLike.congr_fun e₂ (v, w)

/-- Pants with a ball in the right hole give the vector of the state they are glued to. -/
theorem IsStatePairing.vector_eq_of_pants_unit (hr : ¬ 4 ∣ r) (hP : IsStatePairing P)
    {k l : ℤ} {B : DecoratedSurface r}
    {Bu : DecoratedCobordism (empty r) (gradingSphere r k)}
    {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r k))
      (gradingSphere r l)} {R}
    (hBu : Bu.IsUnitBall) (hQ : Q.IsPants l k)
    (hR : IsComposite ((gradingSphere r l).identityCylinder.disjointSum Bu) Q R)
    {W X} (hX : IsComposite W (B.identityCylinder.disjointSum
      (R.relabelIn (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)) X) :
    universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) X =
      universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) W := by
  obtain rfl : k = 0 := hBu.1
  have hn : l = l + 0 := hQ.1
  obtain ⟨M, Xb, R₀, ι, hM, hXb, hc, hι, hw, ha, ha', hpic, hin, hout⟩ := exists_unitSpace r hn
  let L := (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm
  have hR₀ : (R.relabelIn L).IsDiffeomorphic (R₀.relabelIn L) :=
    IsDiffeomorphic.relabelIn ((hR.of_isDiffeomorphic ((isDiffeomorphic_refl _).disjointSum
      (hBu.isDiffeomorphic hXb)) (hQ.isDiffeomorphic hM)
        (isDiffeomorphic_refl R)).isDiffeomorphic hc) L
  let η : ℝ := 1 / 20
  have hη : (0 : ℝ) < η := by norm_num [η]
  let S := gradingSphere r l
  -- the two cobordisms with short collars
  let C := R₀.relabelIn L
  let M₀ := C.withCollars (C.areCollars_shrink hη hη)
  let M₁ := S.identityCylinder.withCollars (S.identityCylinder.areCollars_shrink hη hη)
  have hι₀ : M₀.IsPlanarIn unitRegion.closed ι :=
    (hι.relabelIn L).withCollars (C.areCollars_shrink hη hη)
  obtain ⟨hk₁, hk₂, hk₃, hk₄, hk₅⟩ := cylinderSpace_regular (r := r) l
  let k : M₁.Carrier → E3 := fun p ↦ cylinderSpace p
  let g : M₀.Carrier → E3 := rightMove ∘ ι
  have hg : ContMDiff (collarModel 2) (𝓡 3) ∞ g := rightMove.contMDiff.comp hι₀.1
  have hgd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) g x) := fun x ↦ by
    rw [show differential (collarModel 2) (𝓡 3) g x = _ from
      differential_comp (rightMove.mdifferentiable (by simp) _)
        (hι₀.1.mdifferentiable (by simp) x)]
    exact ((rightMove.mfderivToContinuousLinearEquiv (by simp) (ι x)).injective).comp
      (hι₀.2.2.1 x)
  have hci : ∀ q, g (M₀.bordism.inCollar q) = k (M₁.bordism.inCollar q) := fun ⟨y, z⟩ ↦ by
    refine (congrArg rightMove (hin y (shrinkCoord η z))).trans ?_
    have h := halfLineCoord_shrinkCoord_lt hη z
    have h0 := halfLineCoord_nonneg (shrinkCoord η z)
    exact rightMove_shellMap y (t := intervalCollar (shrinkCoord η z)) (by
      show collarProfile (halfLineCoord (shrinkCoord η z)) ≤ 1 / 20
      rw [collarProfile_of_le (by simp only [η] at h; linarith)]
      simp only [η] at h
      linarith)
  have hco : ∀ q, g (M₀.bordism.outCollar q) = k (M₁.bordism.outCollar q) := fun ⟨y, z⟩ ↦
    (congrArg rightMove (hout (y, shrinkCoord η z))).trans
      (rightMove_halfCollar r l y (halfLineCoord_shrinkCoord_lt hη z).le)
  obtain ⟨φ, ho, hi', ho', hφ⟩ := exists_diffeomorph_inSpace M₀ M₁.bordism hg
    (rightMove.injective.comp hι₀.2.1) hgd
    (isOrientationPreserving_rightMove.comp hι₀.2.2.2.1 (rightMove.mdifferentiable (by simp))
      (hι₀.1.mdifferentiable (by simp))) hk₁ hk₂ hk₃ hk₄
    ((range_comp _ _).trans ((congrArg (rightMove '' ·) hι₀.2.2.2.2.1).trans
      (image_rightMove_unitRegion.trans hk₅.symm)))
    (fun x ↦ hci (x, 0)) fun y ↦ hco (y, 0)
  let T := transportAlong φ ho hi' ho'
  have hTa : T.HasAdaptedCollar := hasAdaptedCollar_transportAlong φ ho hi' ho'
    ((ha.relabelIn L).withCollars_shrink hη hη) (hk₁.mdifferentiable (by simp)) hk₂ hk₃ hφ
    (exists_speed_of_eq (hg.mdifferentiable (by simp)) (hk₁.mdifferentiable (by simp))
      (M₀.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
      (M₁.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)) hco)
  have hTa' : T.HasAdaptedInCollar := hasAdaptedInCollar_transportAlong φ ho hi' ho'
    ((ha'.relabelIn L).withCollars_shrink hη hη) (hk₁.mdifferentiable (by simp)) hk₂ hk₃ hφ
    (exists_speed_of_eq (hg.mdifferentiable (by simp)) (hk₁.mdifferentiable (by simp))
      (M₀.bordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp))
      (M₁.bordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)) hci)
  -- the transported pants in the region
  let ι₁ : T.Carrier → E3 := rightMove.symm ∘ k
  have hι₁φ : ∀ x, ι₁ (φ x) = ι x := fun x ↦
    (congrArg rightMove.symm (hφ x)).trans (rightMove.symm_apply_apply _)
  have hι₁ : T.IsPlanarIn unitRegion.closed ι₁ :=
    hι₀.transportAlong φ ho hi' ho' (rightMove.symm.contMDiff.comp hk₁)
      (rightMove.symm.injective.comp hk₂)
      (fun x ↦ by
        rw [show differential (collarModel 2) (𝓡 3) ι₁ x = _ from differential_comp
          (rightMove.symm.mdifferentiable (by simp) _) (hk₁.mdifferentiable (by simp) x)]
        exact ((rightMove.symm.mfderivToContinuousLinearEquiv (by simp) (k x)).injective).comp
          (hk₃ x))
      (isOrientationPreserving_rightMove.symm_diffeomorph.comp hk₄
        (rightMove.symm.mdifferentiable (by simp)) (hk₁.mdifferentiable (by simp)))
      hι₁φ
  have hface : (∀ y : UnitSphere 2, ι₁ (T.bordism.inFace y) = shellMap (-2) (y, 0)) ∧
      ∀ y : UnitSphere 2, ι₁ (T.bordism.outFace y) = (4 : ℝ) • (y : E3) := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · refine (congrArg ι₁ (hi' y).symm).trans ((hι₁φ _).trans ?_)
      refine (congrArg (fun u ↦ ι (C.bordism.inCollar (y, u))) (shrinkCoord_zero hη)).trans ?_
      exact (hin y 0).trans (congrArg (shellMap (-2)) (S.identityBordism_inFace y))
    · refine (congrArg ι₁ (ho' y).symm).trans ((hι₁φ _).trans ?_)
      refine (congrArg (fun u ↦ ι (C.bordism.outCollar (y, u))) (shrinkCoord_zero hη)).trans ?_
      refine (hout (y, 0)).trans ?_
      show (0 : E3) + RadialCollar.radius (-1 / 4) 4 (halfLineCoord 0) • (y : E3) = _
      rw [halfLineCoord_zero, RadialCollar.radius_zero, zero_add]
  have hb : ∀ x ∈ (collarModel 2).boundary T.Carrier, ι₁ x ∉ unitRegion.inner := by
    intro x hx h
    rw [RoundRegion.mem_inner] at h
    rw [T.bordism.boundary_eq] at hx
    rcases hx with ⟨⟨(y : UnitSphere 2), u⟩, rfl : u = 0, rfl⟩ |
      ⟨⟨(y : UnitSphere 2), u⟩, rfl : u = 0, rfl⟩
    · have h' := h.2 (0 : Fin 1)
      rw [show ι₁ (T.bordism.inCollar (y, 0)) = shellMap (-2) (y, 0) from hface.1 y] at h'
      have hy := norm_shellMap_sub (-2) (y, (0 : Icc (0 : ℝ) 1))
      simp [unitRegion, dist_eq_norm, hy, shellRadius_ends.1] at h'
    · have h' := h.1
      rw [show ι₁ (T.bordism.outCollar (y, 0)) = (4 : ℝ) • (y : E3) from hface.2 y] at h'
      simp [unitRegion, norm_smul, norm_eq_of_mem_sphere] at h'
  have hbase : ∀ x ∈ T.basePoints, ι₁ x 2 < 0 := by
    rintro x (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · refine (congrArg (fun v : E3 ↦ v 2) (hface.1 _)).trans_lt ?_
      show (planePoint (-2) 0 + shellRadius 0 • (SphereCurves.southPole : E3)) 2 < 0
      simp [shellRadius_ends.1, SphereCurves.southPole]
    · refine (congrArg (fun v : E3 ↦ v 2) (hface.2 _)).trans_lt ?_
      show ((4 : ℝ) • (SphereCurves.southPole : E3)) 2 < 0
      simp [SphereCurves.southPole]
  have hcolour := nontrivial_unitStrandColour r hpic
  have hcol : ∀ e u u', UnrolledWeightModule.weightDegree u (T.graph.strandColour e) →
      UnrolledWeightModule.weightDegree u' (T.graph.strandColour e) → u = u' := by
    intro e u u' h h'
    have : Nontrivial (T.graph.strandColour e).obj := by
      rcases e with i | i
      exacts [hcolour (.inl i), hcolour (.inr i)]
    exact UnrolledWeightModule.weightDegree_inj (X := T.graph.strandColour e) h h'
  -- the drawing
  obtain ⟨χ, δ, x, x', A, A', hδ, hχ, hm, hz, hA, hA', hoff, hcp⟩ := exists_unit_drawing l r
  have hmk : range χ ⊆ range k := by
    rw [hk₅, ← image_rightMove_unitRegion]
    refine hm.trans (image_rightMove.symm.trans_subset (image_mono ?_))
    rw [closed_unitRegion]
    exact sdiff_subset_sdiff_right
      (show ball (planePoint (-2) 0) (1 / 4) ⊆ _ from subset_iUnion_of_subset (0 : Fin 3) (by
        simp [rightCentres]))
  obtain ⟨χ₀, hχ₀, hval⟩ :=
    exists_lift_chart (o := M₁.bordism.orientation) hk₁ hk₂ hk₃ hk₄ hχ hmk
  have hF : ((RibbonPicture.ofGraph T.graph).map k : SpacePicture _ _) =
      (unitPicture r l).map rightMove := by
    rw [ofGraph_transportAlong φ ho hi' ho',
      RibbonPicture.map_map _ (φ.mdifferentiable (by simp)) (hk₁.mdifferentiable (by simp)),
      show k ∘ φ = rightMove ∘ ι from funext hφ, ← hpic]
    exact (RibbonPicture.map_map _ (hι.1.mdifferentiable (by simp))
      (rightMove.mdifferentiable (by simp))).symm
  have hF' : ((RibbonPicture.ofGraph M₁.graph).map k : SpacePicture _ _) = cylinderPicture r l :=
    rfl
  have hbox : k ⁻¹' (χ '' closedBox) = χ₀ '' closedBox := by
    rw [← show k ∘ χ₀ = χ from funext hval, image_comp, hk₂.preimage_image]
  have hpos : ∀ v, 0 < rightMove.symm v 2 ↔ 0 < v 2 := symm_pos_iff exists_pos_rightMove
  have hM₁ : M₁.IsPlanarIn (shellSet 0) (fun p : M₁.Carrier ↦ shellMap 0 p) :=
    (isHolePiece_shell (r := r) l 0).planar.withCollars _
  have hvar : T.IsVariation M₁ (Diffeomorph.refl (collarModel 2) M₁.Carrier ∞)
      (χ₀ '' closedBox) := by
    refine @IsPlanarIn.isVariation_of_picture _ _ _ _ T M₁ unitRegion ι₁ hι₁ hb rfl
      (fun _ ↦ by simp [unitRegion]) hbase hcol (Diffeomorph.refl (collarModel 2) M₁.Carrier ∞)
      (isOrientationPreserving_id _) hw.symm (fun _ ↦ rfl) (fun _ ↦ rfl) χ₀ hχ₀
      (fun w hw' ↦
        ((hpos _).2 ((hz w hw').trans_eq (congrArg (fun v : E3 ↦ v 2) (hval w).symm))).le) ?_ ?_ ?_
    · rw [← hbox]
      exact restrict_eq_of_space hk₂ hk₃ hF hF' hoff
    · intro c q hq
      rw [← hbox]
      exact hcp (k ∘ fun u : Icc (0 : ℝ × ℝ) 1 ↦ T.graph.coupon c u, _)
        ((congrArg RibbonPicture.coupons hF).subset ⟨_, ⟨c, rfl⟩, rfl⟩) ⟨q, hq⟩
    · intro a b γ hpa hpb h
      refine hM₁.2.2.2.2.2.2.2 a b γ hpa hpb fun t ↦ ?_
      have h' : ¬0 < cylinderMove (shellMap 0 (γ t).1) 2 :=
        fun hp ↦ (not_lt.2 (h t)) ((hpos _).2 hp)
      obtain ⟨c, hc, -, e⟩ := exists_pos_cylinderMove (shellMap 0 (γ t).1)
      rw [e] at h'
      exact not_lt.1 fun hp ↦ h' (mul_pos hc hp)
  have hWc : IsComposite W (B.identityCylinder.disjointSum S.identityCylinder) W :=
    (isComposite_identityCylinder W).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (B.isDisjointUnion_identityCylinder S).isDiffeomorphic_disjointSum (isDiffeomorphic_refl _)
  exact hP.vector_eq_of_showsInCube (M₀ := T) (M₁ := M₁) hr hχ₀ hvar
    (showsInCube_of_space hk₁ hk₂ hk₃ hχ₀ hval hF hA.2.2.2 hA.1 hA.2.1 hA.2.2.1)
    (showsInCube_of_space hk₁ hk₂ hk₃ hχ₀ hval hF' hA'.2.2.2 hA'.1 hA'.2.1 hA'.2.2.1) hδ
    ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_singleton_self _))), by
        simpa using UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0⟩
    (UnrolledWeightModule.eval_unitDiagram r l)
    hTa hTa' (S.hasAdaptedCollar_identityCylinder.withCollars_shrink hη hη)
    (S.hasAdaptedInCollar_identityCylinder.withCollars_shrink hη hη)
    (hR₀.trans ((C.isDiffeomorphic_withCollars (C.areCollars_shrink hη hη)).trans
      (isDiffeomorphic_transportAlong φ ho hi' ho')))
    (S.identityCylinder.isDiffeomorphic_withCollars (S.identityCylinder.areCollars_shrink hη hη))
    hX hWc

end Canon

end
