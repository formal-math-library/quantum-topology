/-
Foldings of good morphisms.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodLevels

/-!
# Foldings of good morphisms

Folding the images of a pointing under two maps to `⟨1⟩` gives its image under their sum, exactly.
So folding two good isomorphisms with good inverses into the images of a framed pointing gives a
good isomorphism with a good inverse.

* `BraidedDualizability.TensBridge.LabelData.unitAt_fold`: folding the unit.
* `BraidedDualizability.TensBridge.LabelData.tensorPoint_fold`: folding pointings.
* `BraidedDualizability.TensBridge.LabelData.isGood_foldIso`: folding good isomorphisms.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram PrTensor

namespace BraidedDualizability.TensBridge.LabelData

variable {P : SegalGamma ⥤ Cat.{v, v}} (hP : SegalDiagram P) {E : gammaLevel P 0} {m : ℕ}
  {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit a b c)

variable (E) in
/-- Folding the images of the unit gives the image of the unit. -/
theorem unitAt_fold :
    hP.fold s (unitAt hP E a).hom (unitAt hP E b).hom =
      (hP.leftIso hP.unitObj).hom ≫ (unitAt hP E c).hom := by
  let fz := (gammaPr P gammaFromZero).map (hP.zeroIso (hP.lift Fin.elim0) E).hom
  have hE : E = (gammaPr P (gammaToZero 0)).obj E := by
    rw [SegalGamma.hom_zero_ext (gammaToZero 0) (@CategoryStruct.id SegalGamma _ (0 : ℕ))]
    exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.map_id _)) E).symm
  have e := hP.fold_comp s (SegalGamma.unitHom m)
    (a' := gammaToZero 0 ≫ gammaFromZero) (b' := gammaFromZero) (c' := gammaFromZero)
    (SegalGamma.hom_zero_ext _ _) (SegalGamma.hom_zero_ext _ _) (SegalGamma.hom_zero_ext _ _)
    (GammaSplit.unitLeft gammaFromZero) (W := E) (hP.baseIso E).hom fz
  rw [← hP.leftIso_fold, Category.assoc, hP.baseIso_hom_of_eq E hE] at e
  refine (Eq.trans ?_ e.symm).trans ?_
  · simp [fz, unitAt, SegalDiagram.cmp, eqToHom_app]
  · simp [fz, unitAt, SegalDiagram.cmp, eqToHom_app]

variable {W : gammaLevel P m} (p : zeroImage E m ⟶ W)

/-- Folding the images of a pointing gives the image of the pointing. -/
theorem tensorPoint_fold :
    letI := hP.monoidalCategory
    tensorPoint (pointAt hP p a) (pointAt hP p b) ≫ hP.fold s (𝟙 _) (𝟙 _) = pointAt hP p c := by
  let := hP.monoidalCategory
  refine (Category.assoc _ _ _).trans ((congrArg ((λ_ _).inv ≫ ·)
    ((hP.map_comp_fold s _ _ _ _).trans ?_)).trans (Iso.inv_hom_id_assoc (hP.leftIso hP.unitObj) _))
  rw [Category.comp_id, Category.comp_id, pointAt, pointAt, ← hP.fold_comp_map,
    unitAt_fold hP E s, Category.assoc]
  rfl

variable {k : Type u} [Field k]
  {L : @LabelData k _ (gammaLevel P 1) _ hP.monoidalCategory} {p}

/-- Folding good isomorphisms with good inverses gives one. -/
theorem isGood_foldIso (hp : IsFramedAt hP L p) {x y : gammaLevel P 1} {q : hP.unitObj ⟶ x}
    {r : hP.unitObj ⟶ y} (i : x ≅ (gammaPr P a).obj W) (j : y ≅ (gammaPr P b).obj W)
    (hi : letI := hP.monoidalCategory; L.IsGood q (pointAt hP p a) i.hom)
    (hi' : letI := hP.monoidalCategory; L.IsGood (pointAt hP p a) q i.inv)
    (hj : letI := hP.monoidalCategory; L.IsGood r (pointAt hP p b) j.hom)
    (hj' : letI := hP.monoidalCategory; L.IsGood (pointAt hP p b) r j.inv) :
    letI := hP.monoidalCategory
    L.IsGood (tensorPoint q r) (pointAt hP p c) (hP.foldIso s i j).hom ∧
      L.IsGood (pointAt hP p c) (tensorPoint q r) (hP.foldIso s i j).inv := by
  let := hP.monoidalCategory
  let F : (gammaPr P a).obj W ⊗ (gammaPr P b).obj W ≅ (gammaPr P c).obj W :=
    hP.foldIso s (Iso.refl _) (Iso.refl _)
  have hF : hP.foldIso s i j = tensorIso i j ≪≫ F := by
    ext
    change _ = hP.tensorFunctor.map (i.hom ×ₘ j.hom) ≫ hP.fold s (𝟙 _) (𝟙 _)
    rw [hP.map_comp_fold, Category.comp_id, Category.comp_id]
    rfl
  have hab := (hp a).tensor (hp b)
  have h₁ := hab.isGood_iso F
  have h₂ := hab.isGood_iso_inv F
  have hFp : tensorPoint (pointAt hP p a) (pointAt hP p b) ≫ F.hom = pointAt hP p c :=
    tensorPoint_fold hP s p
  rw [hFp] at h₁ h₂
  rw [hF]
  exact ⟨(hi.tensor hj).comp h₁, h₂.comp (hi'.tensor hj')⟩

end BraidedDualizability.TensBridge.LabelData

end
