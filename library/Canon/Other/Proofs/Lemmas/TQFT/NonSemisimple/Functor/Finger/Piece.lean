import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.AlongComp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarLevel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Model

/-!
# Finger caps in collars

A cobordism whose collar meets the graph below height one in vertical arcs and arches over planes
contains every finger cap over these planes, as the upper piece of the level at height one.

## Main definitions

* `Canon.DecoratedCobordism.IsCollarPiece`;
* `Canon.DecoratedCobordism.HasFinger`.

## Main results

* `Canon.DecoratedCobordism.HasFinger.exists_isCollarPiece`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open CollarStretch DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R S T : DecoratedSurface r} {n : ℕ}

/-- `Φ` embeds `C` onto the cylinder laid into the outgoing collar of `W`, the incoming surface
along `ι` onto the level at height one, the graph onto what the graph of `W` is there. Neither
graph has coupons there. -/
structure IsCollarPiece (W : DecoratedCobordism R S) (C : DecoratedCobordism T S)
    (ι : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (Φ : C.Carrier → W.Carrier) : Prop where
  contMDiff : ContMDiff (collarModel 2) (collarModel 2) ∞ Φ
  injective : Injective Φ
  bijective_differential : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) Φ p)
  isOrientationPreserving : IsOrientationPreserving C.bordism.orientation W.bordism.orientation Φ
  isInteriorPoint : ∀ p, (collarModel 2).IsInteriorPoint p → (collarModel 2).IsInteriorPoint (Φ p)
  range_eq : range Φ = {m | 0 ≤ W.bordism.outLevel m}
  apply_outFace : ∀ y, Φ (C.bordism.outFace y) = W.bordism.outFace y
  apply_inFace : ∀ x, Φ (C.bordism.inFace x) = cylinderPart W.bordism.outCollar (ι x, 0)
  image_eq : Φ '' C.graph.image = W.graph.image ∩ {m | 0 ≤ W.bordism.outLevel m}
  strandsAlong_eq : C.graph.strandsAlong (collarModel 2) Φ univ =
    W.graph.strandsAlong (collarModel 2) id {m | 0 ≤ W.bordism.outLevel m}
  couponsAlong_eq : C.graph.couponsAlong id = ∅
  coupon_neg : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, W.bordism.outLevel (W.graph.coupon k q) < 0

/-- Below height one of its outgoing collar the graph is the vertical arcs and arches over the
planes, the arches of colour `V`, without coupons. -/
structure HasFinger (W : DecoratedCobordism R S)
    (κ : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier) (V : UnrolledWeightModule r) :
    Prop where
  planes : S.IsFingerPlanes κ
  image_inter : W.graph.image ∩ range (cylinderPart W.bordism.outCollar) =
    cylinderPart W.bordism.outCollar '' (planes.fingerGraph V).image
  coupon_notMem : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
    W.graph.coupon k q ∉ range (cylinderPart W.bordism.outCollar)
  strandsAlong_eq : W.graph.strandsAlong (collarModel 2) id
      (range (cylinderPart W.bordism.outCollar)) =
    (planes.fingerGraph V).strandsAlong (collarModel 2) (cylinderPart W.bordism.outCollar) univ

variable {W : DecoratedCobordism R S} {C : DecoratedCobordism T S}
  {κ : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier} {V : UnrolledWeightModule r}

/-- A finger cap is the upper piece of a cobordism with fingers over the same planes. -/
theorem HasFinger.exists_isCollarPiece (hW : W.HasFinger κ V) (hC : C.IsFingerCap κ V) :
    ∃ (ι : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (θ : S.Tube → C.Carrier)
      (Φ : C.Carrier → W.Carrier), W.IsCollarPiece C ι Φ ∧
      ContMDiff (collarModel 2) (collarModel 2) ∞ θ ∧ Bijective θ ∧
      (∀ p, Bijective (differential (collarModel 2) (collarModel 2) θ p)) ∧
      IsOrientationPreserving S.identityBordism.orientation C.bordism.orientation θ ∧
      (∀ y, θ (y, 1) = C.bordism.outFace y) ∧ (∀ x, θ (ι x, 0) = C.bordism.inFace x) ∧
      ι '' range T.basePoint = range S.basePoint ∧
      (∀ p, Φ (θ p) = cylinderPart W.bordism.outCollar p) ∧
      C.graph.image = θ '' (hW.planes.fingerGraph V).image ∧
      C.graph.strandsAlong (collarModel 2) id univ =
        (hW.planes.fingerGraph V).strandsAlong (collarModel 2) θ univ ∧
      ∀ (p q : C.Complement) (γ : Path p q) (hp : p ∈ Subtype.val ⁻¹' C.basePoints)
        (hq : q ∈ Subtype.val ⁻¹' C.basePoints),
        (∀ t, ∃ k s, (γ t : C.Carrier) = θ (S.basePoint k, s)) →
          RelativeCohomologyOne.pathValue γ hp hq C.omega = 0 := by
  obtain ⟨hκ, ι, θ, hθ, hbij, himm, hor, htop, hbot, hbase, himg, hcou, hstr, hpath⟩ := hC
  set L := cylinderPart W.bordism.outCollar
  have hcl := W.bordism.isOpenEmbedding_outCollar
  have hθb : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) θ p) := fun p ↦
    ⟨himm p, (LinearMap.injective_iff_surjective
      (f := (differential (collarModel 2) (collarModel 2) θ p).toLinearMap)).1 (himm p)⟩
  have hLb : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) L p) := fun p ↦
    ⟨W.bordism.injective_differential_cylinderPart p, (LinearMap.injective_iff_surjective
      (f := (differential (collarModel 2) (collarModel 2) L p).toLinearMap)).1
        (W.bordism.injective_differential_cylinderPart p)⟩
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let h : S.Tube ≃ₜ C.Carrier := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective θ hbij) hθ.continuous
  have hsymm : ContMDiff (collarModel 2) (collarModel 2) ∞ h.symm :=
    contMDiff_symm_of_bijective_mfderiv h hθ hθb
  set Φ : C.Carrier → W.Carrier := L ∘ h.symm with hΦ
  have hΦθ : ∀ p, Φ (θ p) = L p := fun p ↦ congrArg L (h.symm_apply_apply p)
  have hΦs : ContMDiff (collarModel 2) (collarModel 2) ∞ Φ :=
    W.bordism.contMDiff_cylinderPart.comp hsymm
  have hcomp : ∀ p, differential (collarModel 2) (collarModel 2) L p =
      (differential (collarModel 2) (collarModel 2) Φ (θ p)).comp
        (differential (collarModel 2) (collarModel 2) θ p) := fun p ↦ by
    rw [← differential_comp ((hΦs _).mdifferentiableAt (by simp))
      ((hθ p).mdifferentiableAt (by simp)), show Φ ∘ θ = L from funext hΦθ]
  have hrange : range L = {m | 0 ≤ W.bordism.outLevel m} :=
    Set.ext fun m ↦ W.bordism.outLevel_nonneg_iff.symm
  refine ⟨ι, θ, Φ, ?_, hθ, hbij, hθb, hor, htop, hbot, hbase, hΦθ, himg, hstr, hpath⟩
  refine ⟨hΦs, (injective_cylinderPart hcl).comp h.symm.injective, fun x ↦ ?_, fun x ↦ ?_,
    fun x hx ↦ ?_, ?_, fun y ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_, fun k q hq ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hbij.2 x
    have hp : Bijective (differential (collarModel 2) (collarModel 2) Φ (θ p) ∘
        differential (collarModel 2) (collarModel 2) θ p) := by
      rw [← ContinuousLinearMap.coe_comp', ← hcomp]
      exact hLb p
    exact (Bijective.of_comp_iff _ (hθb p)).1 hp
  · obtain ⟨p, rfl⟩ := hbij.2 x
    have hθp : PreservesOrientationAt S.surface.cylinderOrientation C.bordism.orientation θ p :=
      hor p
    have hLp : PreservesOrientationAt S.surface.cylinderOrientation W.bordism.orientation
        (Φ ∘ θ) p := by
      rw [show Φ ∘ θ = L from funext hΦθ]
      exact W.bordism.isOrientationPreserving_cylinderPart p
    exact PreservesOrientationAt.of_comp_right hθp hLp ((hΦs _).mdifferentiableAt (by simp))
      ((hθ p).mdifferentiableAt (by simp))
  · obtain ⟨p, rfl⟩ := hbij.2 x
    rw [hΦθ]
    refine W.bordism.isInteriorPoint_cylinderPart
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hp ↦ ?_)
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx ?_
    obtain ⟨p₁, p₂⟩ := p
    rcases (Manifold.boundary_cylinder.le hp) with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain hy : (y, (0 : Icc (0 : ℝ) 1)) = (p₁, p₂) :=
        (Manifold.cylinderCollarBot_zero _).symm.trans hy
      rw [← hy, ← ι.apply_symm_apply y]
      exact (hbot _).symm ▸ C.bordism.inFace_mem_boundary _
    · obtain hy : (y, (1 : Icc (0 : ℝ) 1)) = (p₁, p₂) :=
        (Manifold.cylinderCollarTop_zero _).symm.trans hy
      rw [← hy]
      exact (htop _).symm ▸ C.bordism.outFace_mem_boundary _
  · rw [← hrange, hΦ, range_comp, h.symm.surjective.range_eq, image_univ]
  · rw [← htop, hΦθ]
    show W.bordism.outCollar (y, cylinderCoord 1) = W.bordism.outCollar (y, 0)
    congr 2
    exact Manifold.halfLineCoord_eq_zero.1 (by rw [halfLineCoord_cylinderCoord]; simp)
  · rw [← hbot, hΦθ]
  · rw [← hrange, hW.image_inter, himg, image_image]
    exact image_congr fun p _ ↦ hΦθ p
  · refine Eq.trans ?_ (hrange ▸ hW.strandsAlong_eq).symm
    rw [← show Φ ∘ θ = cylinderPart W.bordism.outCollar from funext hΦθ,
      show C.graph.strandsAlong (collarModel 2) Φ univ =
        C.graph.strandsAlong (collarModel 2) (Φ ∘ id) univ from rfl]
    exact EmbeddedRibbonGraph.strandsAlong_comp_congr
      (fun e t _ _ ↦ ⟨mdifferentiableAt_id, (hΦs _).mdifferentiableAt (by simp)⟩)
      (fun e t _ _ ↦ ⟨(hθ _).mdifferentiableAt (by simp), (hΦs _).mdifferentiableAt (by simp)⟩)
      hstr
  · rw [hcou]
    exact range_eq_empty _
  · exact not_le.1 fun hle ↦ hW.coupon_notMem k q hq (W.bordism.outLevel_nonneg_iff.1 hle)

end Canon.DecoratedCobordism

end
