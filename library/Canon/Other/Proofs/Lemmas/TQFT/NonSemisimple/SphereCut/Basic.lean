import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Variation
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelation

/-!
# Decorated cobordisms cut along spheres

A cobordism is cut along a sphere in its interior when another one, with two capped balls, covers
it by the exterior of the balls: two points of the exterior have one image only in the collars of
the balls, by the change of chart in the collar. The cut is a special exterior variation, which is
a map between cobordisms that is only defined outside a closed set and keeps the collars, the
weight, the boundary relation, the graph and the class.

## Main definitions

* `Canon.DecoratedCobordism.IsExteriorVariation`
* `Canon.Skein.IsCapPicture`: the picture in a capped ball.
* `Canon.DecoratedCobordism.IsSphereCut`

## Main results

* `Canon.DecoratedCobordism.IsExteriorVariation.refl`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The picture in a capped ball of radius four: it is star-shaped about the centre, which it
contains, and in the collar it is a radial row with the ends `t` at the places `x`. -/
structure IsCapPicture (P : SpacePicture κ Coupon) (t : List (TangleEnd κ))
    (x : Fin t.length → ℝ) : Prop where
  center_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P.points
  star : ∀ v ∈ closedBall (0 : E3) 4, v ∈ P.points → ∀ s ∈ Icc (0 : ℝ) 1, s • v ∈ P.points
  row : IsRadialRow (P.restrict collarShell) t x

end Skein

namespace DecoratedCobordism

open Skein (RibbonPicture SpacePicture IsPositiveEmbedding IsCapPicture)
open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

/-- The map `e` carries the part of `M'` outside the closed set `B` onto `M`, by positive local
diffeomorphisms that keep low parts of the collars, with the graph and with the class; the weights
and the boundary relations agree. -/
structure IsExteriorVariation (M M' : DecoratedCobordism S T) (e : M'.Carrier → M.Carrier)
    (B : Set M'.Carrier) : Prop where
  isClosed : IsClosed B
  weight : M'.weight = M.weight
  boundaryRelation : M'.bordism.boundaryRelation = M.bordism.boundaryRelation
  exists_collar : ∃ ε > 0,
    (∀ q : S.surface.Collar, halfLineCoord q.2 < ε →
      M'.bordism.inCollar q ∉ B ∧ e (M'.bordism.inCollar q) = M.bordism.inCollar q) ∧
    ∀ q : T.surface.Collar, halfLineCoord q.2 < ε →
      M'.bordism.outCollar q ∉ B ∧ e (M'.bordism.outCollar q) = M.bordism.outCollar q
  isLocalDiffeomorphAt : ∀ p ∉ B, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ e p
  positive : ∀ p ∉ B, PreservesOrientationAt M'.bordism.orientation M.bordism.orientation e p
  image_compl : e '' Bᶜ = univ
  picture : (((RibbonPicture.ofGraph M'.graph).restrict Bᶜ).map e :
      RibbonPicture _ _ (collarModel 2) M.Carrier) = RibbonPicture.ofGraph M.graph
  exists_class : ∃ (f : C(↥(M'.graph.image ∪ B)ᶜ, M.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' M'.basePoints) (Subtype.val ⁻¹' M.basePoints))
      (j : C(↥(M'.graph.image ∪ B)ᶜ, M'.Complement))
      (hj : MapsTo j (Subtype.val ⁻¹' M'.basePoints) (Subtype.val ⁻¹' M'.basePoints)),
    (∀ p, (f p : M.Carrier) = e p.1) ∧ (∀ p, (j p : M'.Carrier) = p.1) ∧
      RelativeCohomologyOne.map f hf M.omega = RelativeCohomologyOne.map j hj M'.omega

/-- `M` is `M'` less the two capped balls of the charts `φ₁` and `φ₂` with the boundaries glued,
along a sphere crossed by the ends `t`; the balls show the pictures `P₁` and `P₂`. -/
structure IsSphereCut (M M' : DecoratedCobordism S T) (φ₁ φ₂ : E3 → M'.Carrier)
    (e : M'.Carrier → M.Carrier) (t : List (TangleEnd (UnrolledWeightModule r)))
    (x : Fin t.length → ℝ)
    (P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :
    Prop where
  exterior : IsExteriorVariation M M' e (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)
  chart₁ : IsPositiveEmbedding M'.bordism.orientation φ₁
  chart₂ : IsPositiveEmbedding M'.bordism.orientation φ₂
  disjoint : Disjoint (φ₁ '' closedBall 0 4) (φ₂ '' closedBall 0 4)
  cap : IsCapPicture P₁ t x
  center_mem : (0 : E3) ∈ P₂.points
  star : ∀ v ∈ closedBall (0 : E3) 4, v ∈ P₂.points → ∀ s ∈ Icc (0 : ℝ) 1, s • v ∈ P₂.points
  ball₁ : (RibbonPicture.ofGraph M'.graph).restrict (φ₁ '' closedBall 0 4) =
    (P₁.map φ₁ : RibbonPicture _ _ (collarModel 2) M'.Carrier)
  ball₂ : (RibbonPicture.ofGraph M'.graph).restrict (φ₂ '' closedBall 0 4) =
    (P₂.map φ₂ : RibbonPicture _ _ (collarModel 2) M'.Carrier)
  turn : ∀ v ∈ collarShell, e (φ₁ v) = e (φ₂ (sphereTurn v))
  eq_iff : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
    ∀ q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, e p = e q →
      p = q ∨ ∃ v ∈ collarShell, (p = φ₁ v ∧ q = φ₂ (sphereTurn v)) ∨
        (q = φ₁ v ∧ p = φ₂ (sphereTurn v))

namespace IsExteriorVariation

/-- A cobordism is an exterior variation of itself, outside nothing. -/
theorem refl (M : DecoratedCobordism S T) : IsExteriorVariation M M id ∅ where
  isClosed := isClosed_empty
  weight := rfl
  boundaryRelation := rfl
  exists_collar := ⟨1, one_pos, fun _ _ ↦ ⟨notMem_empty _, rfl⟩,
    fun _ _ ↦ ⟨notMem_empty _, rfl⟩⟩
  isLocalDiffeomorphAt p _ := (Diffeomorph.refl _ M.Carrier ∞).isLocalDiffeomorph p
  positive p _ := isOrientationPreserving_id _ p
  image_compl := by simp
  picture := by
    simp [RibbonPicture.map, RibbonPicture.restrict, RibbonPicture.ribbons, RibbonPicture.coupons,
      RibbonPicture.ofGraph, tangentMap_id, range]
  exists_class :=
    let j : C(↥(M.graph.image ∪ ∅)ᶜ, M.Complement) :=
      ⟨fun p ↦ ⟨p.1, fun h ↦ p.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
    ⟨j, fun _ h ↦ h, j, fun _ h ↦ h, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

variable {M M' : DecoratedCobordism S T} {e : M'.Carrier → M.Carrier} {B : Set M'.Carrier}
  (h : IsExteriorVariation M M' e B)
include h

lemma inFace (y : S.surface.carrier) :
    M'.bordism.inFace y ∉ B ∧ e (M'.bordism.inFace y) = M.bordism.inFace y := by
  obtain ⟨ε, hε, hi, -⟩ := h.exists_collar
  exact hi (y, 0) (by simpa using hε)

lemma outFace (y : T.surface.carrier) :
    M'.bordism.outFace y ∉ B ∧ e (M'.bordism.outFace y) = M.bordism.outFace y := by
  obtain ⟨ε, hε, -, ho⟩ := h.exists_collar
  exact ho (y, 0) (by simpa using hε)

lemma continuousOn : ContinuousOn e Bᶜ := fun p hp ↦
  (h.isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt.continuousWithinAt

end IsExteriorVariation

end DecoratedCobordism

end Canon

end
