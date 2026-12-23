/-
Duals of the objects of the part of rigid cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedFolds
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Conservative
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.CopointValid
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.UnitLifts
import Canon.PrTensor.Presentation.Proofs.DualLabels.PointedLifts

/-!
# Duals of pointed objects over `RigidBrTens`

Let the morphisms at `⟨1⟩` of a Segal diagram be the valid pointed 1-morphisms between points over
`RigidBrTens`, and let a monoidal functor read their classes of 1-morphisms. When below every
point there is a pair with invertible zigzags exchanging it with the copoint of another one, all
objects are in exact pairings: the point lifts with an invertible pointing, the copoint with a
valid unit pointing, the evaluation through the first and the coevaluation, by a mate, through the
second. The zigzags fix these lifts, so they are invertible.

* `BraidedDualizability.RigidField.exists_exactPairing_of_readings`: the pairings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w'

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FFT FFT.PointedObj

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {R : SubBrTens k}
  {W W₂ : SimplicialObject (SimplicialObject SSet.{v})} {S S₂ : Type v}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ₂ : W₂ _⦋0⦌ ⟶ discreteSpace S₂} {h : IsMarked σ}
  {h₂ : IsMarked σ₂} {C₀ : Comparison P.complete (MarkedBicat h)} {a₂ : MarkedBicat h₂}
  {Q : SegalGamma ⥤ Cat.{w, w'}} {C : Type*} [Category C] [MonoidalCategory C]
  {Φ : gammaLevel Q 1 ⥤ PointedObj (labelObj P C₀ (vectObj P C₀))} [Φ.Faithful]

/-- **Duals of pointed objects.** Valid pointed 1-morphisms between points, read monoidally on
classes of 1-morphisms, give exact pairings of all objects over pairs with invertible zigzags
exchanging points and copoints. -/
theorem exists_exactPairing_of_readings (hC₀ : ∀ x y, (C₀.hom x y).EssSurj)
    (hA : FreeAdjoints P C₀) (hR : R.IsRigidBrTens) (hQ : SegalDiagram Q)
    (F : FoldReading a₂ Φ)
    (hpoint : ∀ x, IsPoint P C₀ R (Φ.obj x).point)
    (hfull : ∀ {x y} {m : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj}
      (π : FFT.Pointing (Φ.obj x).point (Φ.obj y).point m),
      IsValid P C₀ R (q := (Φ.obj y).point) (t := compArr (Φ.obj x).point m) π →
        ∃ φ : x ⟶ y, Φ.map φ = homMk m π)
    (hvalid : ∀ {x y} (φ : x ⟶ y) {m : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj}
      (π : FFT.Pointing (Φ.obj x).point (Φ.obj y).point m), Φ.map φ = homMk m π →
        IsValid P C₀ R (q := (Φ.obj y).point) (t := compArr (Φ.obj x).point m) π)
    (hunit : letI := hQ.monoidalCategory
      IsInvertible (a := labelObj P C₀ (vectObj P C₀)) (Φ.obj (𝟙_ (gammaLevel Q 1))).point)
    (G : gammaLevel Q 1 ⥤ C) (hG : letI := hQ.monoidalCategory; G.Monoidal)
    (K : ClassReading G Φ)
    (hdual : letI := hQ.monoidalCategory; letI := hG
      ∀ x, ∃ (y : gammaLevel Q 1) (b : PointFrame P C₀ R (Φ.obj y).point)
        (coev : 𝟙_ C ⟶ G.obj y ⊗ G.obj x) (ev : G.obj x ⊗ G.obj y ⟶ 𝟙_ C),
        IsIso (rightSnake coev ev) ∧ IsIso (leftSnake coev ev) ∧
        ∀ (f : (Φ.obj (𝟙_ _)).obj ⟶ (Φ.obj x).obj) (m : (Φ.obj y).obj ⟶ (Φ.obj (𝟙_ _)).obj),
          Nonempty ((Φ.obj (𝟙_ _)).point ≫ f ≅ (Φ.obj x).point) →
          Nonempty (m ≅ copointHom b ≫ (Φ.obj (𝟙_ _)).point) →
            (λ_ (G.obj y)).inv ≫ (ε G ≫ K.cls f) ▷ G.obj y ≫ ev = K.cls m ≫ η G ∧
            coev ≫ (K.cls m ≫ η G) ▷ G.obj x ≫ (λ_ (G.obj x)).hom = ε G ≫ K.cls f) :
    letI := hQ.monoidalCategory
    ∀ x : gammaLevel Q 1, ∃ y, Nonempty (ExactPairing x y) := by
  let := hQ.monoidalCategory
  let := hQ.symmetricCategory
  let := hG
  have hR' : CarrierClosed P C₀ R := .of_rigid hR
  let V : ∀ {z : MarkedBicat h} {q t : MarkedArr h (labelObj P C₀ (vectObj P C₀)) z},
      (q.point ⟶ t.point) → Prop := fun {z q t} π => IsValid P C₀ R (q := q) (t := t) π
  have hiso : ∀ (x : gammaLevel Q 1) {t : MarkedArr h _ (Φ.obj x).obj}
      (π : (Φ.obj x).point.point ⟶ t.point), IsIso π → V π := fun x t π hπ =>
    @IsPoint.isValid_of_isIso k _ A P _ _ C₀ R _ _ _ (hpoint x) hR'.point π
      (isoOfCell (asIso π)).isIso_hom
  have hcomp : ∀ {z : MarkedBicat h} {q t t' : MarkedArr h _ z} (π : q.point ⟶ t.point)
      (θ : t.point ≅ t'.point), V π → V (π ≫ θ.hom) := fun π θ hπ =>
    IsValid.comp_iso hπ (isoOfCell θ)
  refine DualLabels.exists_exactPairing_of_lifts G
    (fun _ _ φ => HasIsoPointing (Φ.map φ)) (fun _ _ φ => IsUnitPointed (Φ.map φ))
    (fun i f hf => ?_) (fun f z hf => F.hasIsoPointing_whiskerRight hQ hf z)
    (fun f g hf hfg => HasIsoPointing.of_comp_left hf (Φ.map_comp f g ▸ hfg))
    (fun a ha _ => K.isIso_of_hasIsoPointing V hfull hiso a ha)
    (fun f i hf => ?_) (fun f z hf => F.isUnitPointed_whiskerRight hQ hf z)
    (fun c b hc _ e => K.isIso_of_isUnitPointed V hfull hiso c hc b e)
    (fun s c f hs _ e => K.exists_lift_right V hfull hvalid hcomp s c f hs e)
    (fun c p f hc hp e => K.exists_lift_left V hfull
      (fun π hu e' => exists_isValid_of_unitPointing hC₀ hA hR (hpoint _) (hpoint _) hu
        (isoOfCell e')) c p f hc hp e) fun x => ?_
  · rw [Φ.map_comp]
    exact (HasIsoPointing.of_isIso (Φ.map i.hom)).comp hf
  · rw [Φ.map_comp]
    exact hf.comp (IsUnitPointed.of_isIso (Φ.map i.hom))
  · obtain ⟨y, b, coev, ev, hr, hl, heq⟩ := hdual x
    obtain ⟨e, he⟩ := isInvertible_iff_exists_equivalence.1 hunit
    let P₀ := (Φ.obj (𝟙_ _)).point
    let f : (Φ.obj (𝟙_ _)).obj ⟶ (Φ.obj x).obj := e.inv ≫ (Φ.obj x).point
    obtain ⟨θ⟩ : Nonempty (P₀ ≫ f ≅ (Φ.obj x).point) :=
      ⟨Bicategory.whiskerRightIso (eqToIso he.symm) f ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso e.unit.symm _ ≪≫ Bicategory.leftUnitor _⟩
    obtain ⟨p, hp⟩ := hfull (m := f) θ.inv ((hpoint x).isValid_of_isIso hR'.point θ.inv)
    obtain ⟨π, hπ, hu⟩ := exists_isValid_copoint hA hR' b hunit
    obtain ⟨c, hc⟩ := hfull (m := copointHom b ≫ P₀) π hπ
    obtain ⟨h₁, h₂⟩ := heq f (copointHom b ≫ P₀) ⟨θ⟩ ⟨Iso.refl _⟩
    rw [← K.map_eq p hp, ← K.map_eq c hc] at h₁ h₂
    have hp' : HasIsoPointing (Φ.map p) := ⟨f, _, hp.symm, ⟨⟨θ.hom, θ.inv_hom_id, θ.hom_inv_id⟩⟩⟩
    exact ⟨y, p, c, coev, ev, hp', ⟨_, π, hc.symm, hu⟩, h₁, h₂, hr, hl⟩

end BraidedDualizability.RigidField

end
