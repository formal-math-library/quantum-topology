/-
Pointings of labelled 1-morphisms between framed points.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.FreeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Values
import Canon.PrTensor.Presentation.Proofs.DualLabels.Labels

/-!
# Pointings of labelled 1-morphisms between framed points

Let `R` contain the braiding reverses of its objects and the algebras on them, as `RigidBrTens`
and `BrFus` do. A labelled 1-morphism of `R` between the objects of two frames gives a valid
pointed 1-morphism between their points, by the free class out of the point of its target.

* `BraidedDualizability.RigidField.point_isOneIn_of_hasBopCells`: points are 1-morphisms of `R`.
* `BraidedDualizability.RigidField.exists_labelledPointing`,
  `exists_isValid_of_label`: pointings of labelled 1-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {R : SubBrTens k}

section Labels

variable {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}

/-- The point of an object is a 1-morphism of a sub-4-category with the algebras on its
objects. -/
theorem point_isOneIn_of_hasBopCells (hR : DualLabels.HasBopCells R)
    (i : (oneLabels P).Bicat C₀) (hi : R.obj i.val.1) :
    IsOneIn P C₀ R (pointLabel P C₀ i) :=
  hR.one_of_toTensCat_eq hi R.obj_vect hi rfl

variable {x y : B} {q : labelObj P C₀ (vectObj P C₀) ⟶ x}
  {r : labelObj P C₀ (vectObj P C₀) ⟶ y} {b : PointFrame P C₀ R q} {b' : PointFrame P C₀ R r}

/-- A 1-morphism of `R` in two frames is pointed by the free class of its composite with the
point. -/
theorem exists_labelledPointing {G : b.obj ⟶ b'.obj} (hG : IsOneIn P C₀ R G) {g : x ⟶ y}
    (ψ : labelHom P C₀ G ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g) :
    ∃ σ : r ⟶ q ≫ g, Nonempty (LabelledPointing b b' σ) := by
  obtain ⟨φ, hφ⟩ := exists_hasRightGenerator_pointLabel P (pointLabel P C₀ b.obj ≫ G)
  exact ⟨_, ⟨⟨G, hG, φ, hφ, ψ, rfl⟩⟩⟩

/-- A 1-morphism of `R` between the objects of two frames gives a validly pointed 1-morphism
between their points. -/
theorem exists_isValid_of_label (hR : DualLabels.HasBopCells R) (b : PointFrame P C₀ R q)
    (b' : PointFrame P C₀ R r) {G : b.obj ⟶ b'.obj} (hG : IsOneIn P C₀ R G) :
    ∃ (g : x ⟶ y) (_ : labelHom P C₀ G ≫ b'.equiv.hom ≅ b.equiv.hom ≫ g) (σ : r ⟶ q ≫ g),
      IsValid P C₀ R σ := by
  let ψ : labelHom P C₀ G ≫ b'.equiv.hom ≅
      b.equiv.hom ≫ b.equiv.inv ≫ labelHom P C₀ G ≫ b'.equiv.hom :=
    (λ_ _).symm ≪≫ whiskerRightIso b.equiv.unit _ ≪≫ α_ _ _ _
  obtain ⟨σ, ⟨c⟩⟩ := exists_labelledPointing hG ψ
  exact ⟨_, ψ, σ, c.isValid (point_isOneIn_of_hasBopCells hR b.obj b.mem)⟩

end Labels

end BraidedDualizability.RigidField

end
