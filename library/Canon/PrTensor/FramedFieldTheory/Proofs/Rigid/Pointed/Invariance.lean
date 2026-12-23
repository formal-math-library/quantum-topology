/-
Valid pointings and good 2-morphisms carried along equivalences.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Laws

/-!
# Pointings carried along equivalences

An equivalence of the target carries frames, valid pointings and good 2-morphisms, and so does an
isomorphism of the point.

* `BraidedDualizability.RigidField.PointFrame.postcompose`: the carried frame.
* `BraidedDualizability.RigidField.IsValid.postcompose`, `IsGood.postcompose`: the carried
  pointings and 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} {x y : B}
  {q t t' : labelObj P C₀ (vectObj P C₀) ⟶ x} {q' : labelObj P C₀ (vectObj P C₀) ⟶ y}

/-- A frame carried along an equivalence of the target. -/
def PointFrame.postcompose (b : PointFrame P C₀ R q) (w : Bicategory.Equivalence x y)
    (ι : q ≫ w.hom ≅ q') : PointFrame P C₀ R q' where
  obj := b.obj
  mem := b.mem
  equiv := Bicategory.Equivalence.mkOfAdjointifyCounit
    (b.equiv.unit ≪≫ whiskerLeftIso b.equiv.hom
        ((λ_ b.equiv.inv).symm ≪≫ whiskerRightIso w.unit b.equiv.inv ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso w.inv
      ((α_ _ _ _).symm ≪≫ whiskerRightIso b.equiv.counit w.hom ≪≫ λ_ _) ≪≫ w.counit)
  iso := (α_ _ _ _).symm ≪≫ whiskerRightIso b.iso w.hom ≪≫ ι

variable {π : q ⟶ t} {π' : q ⟶ t'}

/-- A pointing carried along an equivalence of the target. -/
def Pointing.postcompose {b : PointFrame P C₀ R q} (a : Pointing b π)
    (w : Bicategory.Equivalence x y) (ι : q ≫ w.hom ≅ q') :
    Pointing (b.postcompose w ι) (ι.inv ≫ π ▷ w.hom) where
  one := a.one
  mem := a.mem
  gen := a.gen
  hasRightGenerator := a.hasRightGenerator
  iso := (α_ _ _ _).symm ≪≫ whiskerRightIso a.iso w.hom
  eq := by
    have h : labelCell P C₀ a.gen ▷ b.equiv.hom ≫ a.iso.hom = b.iso.hom ≫ π :=
      (Iso.inv_comp_eq b.iso).1 a.eq
    change ((ι.inv ≫ b.iso.inv ▷ w.hom) ≫ (α_ _ _ _).hom) ≫
        labelCell P C₀ a.gen ▷ (b.equiv.hom ≫ w.hom) ≫ (α_ _ _ _).inv ≫ a.iso.hom ▷ w.hom =
      ι.inv ≫ π ▷ w.hom
    rw [whiskerRight_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      h]

/-- Valid pointings are carried along equivalences of the target. -/
theorem IsValid.postcompose (hπ : IsValid P C₀ R π) (w : Bicategory.Equivalence x y)
    (ι : q ≫ w.hom ≅ q') : IsValid P C₀ R (ι.inv ≫ π ▷ w.hom) := by
  obtain ⟨b, ⟨a⟩⟩ := hπ
  exact ⟨_, ⟨a.postcompose w ι⟩⟩

/-- Good 2-morphisms are carried along equivalences of the target. -/
theorem IsGood.postcompose {μ : t ⟶ t'} (hμ : IsGood P C₀ R π π' μ)
    (w : Bicategory.Equivalence x y) (ι : q ≫ w.hom ≅ q') :
    IsGood P C₀ R (ι.inv ≫ π ▷ w.hom) (ι.inv ≫ π' ▷ w.hom) (μ ▷ w.hom) := by
  obtain ⟨b, a, a', φ, hφ, h⟩ := hμ
  refine ⟨_, a.postcompose w ι, a'.postcompose w ι, φ, hφ, ?_⟩
  change ((α_ _ _ _).inv ≫ a.iso.hom ▷ w.hom) ≫ μ ▷ w.hom =
    labelCell P C₀ φ ▷ (b.equiv.hom ≫ w.hom) ≫ (α_ _ _ _).inv ≫ a'.iso.hom ▷ w.hom
  rw [whiskerRight_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h]

end BraidedDualizability.RigidField

end
