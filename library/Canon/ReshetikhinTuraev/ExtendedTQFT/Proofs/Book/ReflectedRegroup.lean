/-
The associativity equivalences of the first two factors of a product commute with the reflections.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.CircleReflection
import Canon.Lemmas.BordismPresentation.Model.ReflectedPastings
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Cells

/-!
# Regrouping factors and reflections

For the circle the product of three factors, bracketed to the left or to the right, is a surface
glued from two pairs of pants.  The cells which change the brackets carry the reflections of the
surfaces to each other.

## Main results

* `PlanarBook.isReflectedCell_regroup`, `PlanarBook.isReflectedCell_ungroup`.
-/

open Function CategoryTheory Bicategory
open BordismB Oriented Oriented.CobBicat
open BordismPresentation.Model

noncomputable section

namespace FurtherProofs.PlanarBook

section Assoc

variable {m : ℕ} {X Y Z : CobBicat m} {a : X.as.carrier → X.as.carrier}
  {b : Y.as.carrier → Y.as.carrier} {c : Z.as.carrier → Z.as.carrier}

/-- The inverse associativity cylinder has the reflection of a cylinder. -/
theorem isReflection_assocInvApp (ha : Involutive a) (hb : Involutive b) (hc : Involutive c) :
    IsReflection ((tensorAssociator m).assocInvApp X Y Z) (Sum.map a (Sum.map b c))
      (Sum.map (Sum.map a b) c)
      (cylinderReflection (sum X (sum Y Z)).as (Sum.map a (Sum.map b c))) :=
  isReflection_companion (Tight.sumAssoc X Y Z).symm
    (involutive_sumMap ha (involutive_sumMap hb hc)) (by rintro (x | x | x) <;> rfl)

/-- The cancellation of the two associativity cylinders carries reflection to reflection. -/
theorem isReflectedCell_assocCounitIso (ha : Involutive a) (hb : Involutive b)
    (hc : Involutive c) :
    IsReflectedCell ((tensorAssociator m).assocCounitIso X Y Z).hom (Sum.map a (Sum.map b c))
      (Sum.map a (Sum.map b c))
      (mapGlue (cylinderReflection (sum X (sum Y Z)).as (Sum.map a (Sum.map b c)))
        (cylinderReflection (sum (sum X Y) Z).as (Sum.map (Sum.map a b) c)))
      (cylinderReflection (sum X (sum Y Z)).as (Sum.map a (Sum.map b c))) := by
  have h := isReflectedCell_outUnit (f := companion (Tight.sumAssoc X Y Z).symm)
    (ρ₂ := Sum.map a (Sum.map b c)) (isReflection_assocInvApp ha hb hc) (Tight.sumAssoc X Y Z)
    (by rintro ((x | x) | x) <;> rfl)
  rw [← companionComp_hom] at h
  exact isReflectedCell_compareMarks (Tight.symm_trans _) h
    (isReflectedCell_id (isReflection_id (involutive_sumMap ha (involutive_sumMap hb hc))))

end Assoc

variable {I : BuildInput} {σ : BordismB.carrier I.mul → BordismB.carrier I.mul} {P : CobBicat 1}
  {F : P ⟶ CobBicat.of circle} {ρ : P.as.carrier → P.as.carrier}
  {τ : BordismB.carrier F → BordismB.carrier F}

/-- The reflection of the surface of `rightComb`. -/
abbrev rightReflection (σ : BordismB.carrier I.mul → BordismB.carrier I.mul)
    (τ : BordismB.carrier F → BordismB.carrier F) :
    BordismB.carrier (rightComb I.data F) → BordismB.carrier (rightComb I.data F) :=
  mapGlue (Sum.map (cylinderReflection circle circleConj)
    (mapGlue (Sum.map (cylinderReflection circle circleConj) τ) σ)) σ

/-- The reflection of the surface of `leftComb`. -/
abbrev leftReflection (σ : BordismB.carrier I.mul → BordismB.carrier I.mul)
    (τ : BordismB.carrier F → BordismB.carrier F) :
    BordismB.carrier (leftComb I.data F) → BordismB.carrier (leftComb I.data F) :=
  mapGlue (Sum.map σ τ) σ

/-- The associativity equivalences of two factors and a third. -/
theorem isReflectedCell_regroup
    (hm : IsReflection I.mul (Sum.map circleConj circleConj) circleConj σ)
    (hα : IsReflectedCell I.assoc.hom (Sum.map (Sum.map circleConj circleConj) circleConj)
      circleConj (mapGlue (Sum.map σ (cylinderReflection circle circleConj)) σ)
      (mapGlue (cylinderReflection ((circle.sum circle).sum circle)
          (Sum.map (Sum.map circleConj circleConj) circleConj))
        (mapGlue (Sum.map (cylinderReflection circle circleConj) σ) σ)))
    (hF : IsReflection F ρ circleConj τ) :
    IsReflectedCell (regroup I.data F).hom
      (Sum.map (Sum.map circleConj circleConj) ρ) circleConj
      (mapGlue (cylinderReflection ((circle.sum circle).sum P.as)
        (Sum.map (Sum.map circleConj circleConj) ρ)) (rightReflection σ τ))
      (leftReflection σ τ) := by
  have hc : Involutive circleConj := hm.involutive_out
  have hρ : Involutive ρ := hF.involutive_in
  have hid : IsReflection (𝟙 (CobBicat.of circle)) circleConj circleConj
    (cylinderReflection circle circleConj) := isReflection_id hc
  have a3 := isReflection_assocApp (X := CobBicat.of circle) (Y := CobBicat.of circle) (Z := P)
    hc hc hρ
  have a3' := isReflection_assocApp (X := CobBicat.of circle) (Y := CobBicat.of circle)
    (Z := CobBicat.of circle) hc hc hc
  have r1 := hid.sum (hid.sum hF)
  have r2 := hid.sum hm
  have r3 := (hid.sum hid).sum hF
  exact IsReflectedCell.comp (isReflectedCell_whiskerLeft a3 (isReflectedCell_whiskerRight hm
      (isReflectedCell_tensorCompLeft (hid.sum hF) hm hc)))
    (IsReflectedCell.comp (isReflectedCell_whiskerLeft a3 (isReflectedCell_associator r1 r2 hm))
    (IsReflectedCell.comp (isReflectedCell_associator_inv a3 r1 (r2.comp hm))
    (IsReflectedCell.comp (isReflectedCell_whiskerRight (r2.comp hm)
      (isReflectedCell_assocNat hid hid hF).inv)
    (IsReflectedCell.comp (isReflectedCell_associator r3 a3' (r2.comp hm))
    (IsReflectedCell.comp (isReflectedCell_whiskerLeft r3 hα.inv)
    (IsReflectedCell.comp (isReflectedCell_associator_inv r3 (hm.sum hid) hm)
    (isReflectedCell_whiskerRight hm (IsReflectedCell.trans
      (isReflectedCell_tensorator (hid.sum hid) hm hF hid)
      (isReflectedCell_tensorHomIso (IsReflectedCell.trans (isReflectedCell_whiskerRight hm
        (isReflectedCell_tensorIdIso hc hc)) (isReflectedCell_leftUnitor hm))
        (isReflectedCell_rightUnitor hF))))))))))

/-- The associativity equivalences of two factors and a third, read backwards. -/
theorem isReflectedCell_ungroup
    (hm : IsReflection I.mul (Sum.map circleConj circleConj) circleConj σ)
    (hα : IsReflectedCell I.assoc.hom (Sum.map (Sum.map circleConj circleConj) circleConj)
      circleConj (mapGlue (Sum.map σ (cylinderReflection circle circleConj)) σ)
      (mapGlue (cylinderReflection ((circle.sum circle).sum circle)
          (Sum.map (Sum.map circleConj circleConj) circleConj))
        (mapGlue (Sum.map (cylinderReflection circle circleConj) σ) σ)))
    (hF : IsReflection F ρ circleConj τ) :
    IsReflectedCell (ungroup I.data F).hom
      (Sum.map circleConj (Sum.map circleConj ρ)) circleConj (rightReflection σ τ)
      (mapGlue (cylinderReflection (circle.sum (circle.sum P.as))
        (Sum.map circleConj (Sum.map circleConj ρ))) (leftReflection σ τ)) := by
  have hc : Involutive circleConj := hm.involutive_out
  have hρ : Involutive ρ := hF.involutive_in
  have hid : IsReflection (𝟙 (CobBicat.of circle)) circleConj circleConj
    (cylinderReflection circle circleConj) := isReflection_id hc
  have hr : IsReflection (rightComb I.data F) (Sum.map circleConj (Sum.map circleConj ρ))
      circleConj (rightReflection σ τ) := (hid.sum ((hid.sum hF).comp hm)).comp hm
  have ha' := isReflection_assocInvApp (X := CobBicat.of circle) (Y := CobBicat.of circle)
    (Z := P) hc hc hρ
  exact IsReflectedCell.comp (isReflectedCell_leftUnitor_inv hr)
    (IsReflectedCell.comp (isReflectedCell_whiskerRight hr
      (isReflectedCell_assocCounitIso hc hc hρ).inv)
    (IsReflectedCell.comp (isReflectedCell_associator ha' (isReflection_assocApp hc hc hρ) hr)
    (isReflectedCell_whiskerLeft ha' (isReflectedCell_regroup hm hα hF))))

end FurtherProofs.PlanarBook

end
