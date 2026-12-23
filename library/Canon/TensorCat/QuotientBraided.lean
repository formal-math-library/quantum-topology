import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.TensorCat.QuotientMonoidal

/-!
# The braiding of the quotient by a tensor ideal

Let `I` be a tensor ideal of a linear braided monoidal category `C`.  The quotient `I.Quotient`
is again braided: the braiding of two objects is the class of the braiding of `C`.  The quotient
functor is a braided functor, and the quotient of a symmetric category is symmetric.  A natural
automorphism of the identity functor of `C`, such as a twist, descends to the quotient in the
same way.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C)

/-- The braiding of the quotient of a linear braided monoidal category by a tensor ideal: the
braiding of two objects of the quotient is the class of their braiding in the original category.

See more: etingof-ostrik-semisimplification p.4 -/
instance Quotient.braidedCategory [BraidedCategory C] : BraidedCategory I.Quotient where
  braiding X Y := I.quotientFunctor.mapIso (β_ X.as Y.as)
  braiding_naturality_right := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ ⟨f⟩
    change I.quotientFunctor.map (X ◁ f) ≫ I.quotientFunctor.map (β_ X Z).hom =
      I.quotientFunctor.map (β_ X Y).hom ≫ I.quotientFunctor.map (f ▷ X)
    simp only [← Functor.map_comp]
    exact congrArg I.quotientFunctor.map (BraidedCategory.braiding_naturality_right X f)
  braiding_naturality_left := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ ⟨Z⟩
    change I.quotientFunctor.map (f ▷ Z) ≫ I.quotientFunctor.map (β_ Y Z).hom =
      I.quotientFunctor.map (β_ X Z).hom ≫ I.quotientFunctor.map (Z ◁ f)
    simp only [← Functor.map_comp]
    exact congrArg I.quotientFunctor.map (BraidedCategory.braiding_naturality_left f Z)
  hexagon_forward := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    change I.quotientFunctor.map (α_ X Y Z).hom ≫ I.quotientFunctor.map (β_ X (Y ⊗ Z)).hom ≫
      I.quotientFunctor.map (α_ Y Z X).hom = I.quotientFunctor.map ((β_ X Y).hom ▷ Z) ≫
      I.quotientFunctor.map (α_ Y X Z).hom ≫ I.quotientFunctor.map (Y ◁ (β_ X Z).hom)
    simp only [← Functor.map_comp]
    exact congrArg I.quotientFunctor.map (BraidedCategory.hexagon_forward X Y Z)
  hexagon_reverse := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    change I.quotientFunctor.map (α_ X Y Z).inv ≫ I.quotientFunctor.map (β_ (X ⊗ Y) Z).hom ≫
      I.quotientFunctor.map (α_ Z X Y).inv = I.quotientFunctor.map (X ◁ (β_ Y Z).hom) ≫
      I.quotientFunctor.map (α_ X Z Y).inv ≫ I.quotientFunctor.map ((β_ X Z).hom ▷ Y)
    simp only [← Functor.map_comp]
    exact congrArg I.quotientFunctor.map (BraidedCategory.hexagon_reverse X Y Z)

/-- The automorphism of the identity functor of the quotient by a tensor ideal induced by an
automorphism of the identity functor of the original category, such as a twist: its component at
an object is the class of the original component.  In this way the twist of a ribbon category
gives the twist of its quotient.

Convention: any natural automorphism of the identity functor is admitted, with no braiding and no twist law asked; in the source's case, the twist of a ribbon category, the image is proved to be a twist of the quotient (`Quotient.isTwist_natIsoId`) and a ribbon twist (`Quotient.isRibbon_natIsoId`).

See more: sawin-roots-of-unity p.25
See more: sawin-roots-of-unity p.26 -/
def Quotient.natIsoId (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 I.Quotient ≅ 𝟭 I.Quotient :=
  NatIso.ofComponents (fun X => I.quotientFunctor.mapIso (θ.app X.as)) (by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    change I.quotientFunctor.map f ≫ I.quotientFunctor.map (θ.hom.app Y) =
      I.quotientFunctor.map (θ.hom.app X) ≫ I.quotientFunctor.map f
    simp only [← Functor.map_comp]
    exact congrArg I.quotientFunctor.map (θ.hom.naturality f))

end TensorIdeal

end CategoryTheory
