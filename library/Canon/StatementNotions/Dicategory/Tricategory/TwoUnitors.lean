/-
2-unitors of tricategories, and those of the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.TwoUnitorNaturality
import Canon.StatementNotions.Dicategory.Tricategory.Associator

/-!
# The 2-unitors of the tricategory of a dicategory object

In a threefold composite in a tricategory, an identity can be absorbed before or after the
associator moves the brackets. The 2-unitors compare the two ways, naturally in 2-morphisms. This
file defines those for the associators and the unitors of a dicategory object.

## Main definitions

* `StatementNotions.TricategoryTwoUnitors`: the 2-unitors for the associators and the unitors of a
  tricategory.
* `StatementNotions.HomBicategory.twoUnitors C`: those of a dicategory object `C`.
-/

universe w v u u₀

noncomputable section

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open CategoryTheory.Bicategory hiding pasteNat idNat
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

section

open AlgebraicTricategory

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  (associator : ∀ a b c d : Obj, assocSource comp a b c d ≌ assocTarget comp a b c d)
  (leftUnitor : ∀ a b : Obj, idComp comp id a b ≌ Pseudofunctor.id (Hom a b))
  (rightUnitor : ∀ a b : Obj, compId comp id a b ≌ Pseudofunctor.id (Hom a b))

/-- The **2-unitors** of a tricategory with composition functors `comp` and identities `id`: three
invertible modifications that relate the unitors to the associator. In a composite of two
1-morphisms and an identity, the identity stands in the first, in the second or in the third place,
and it is absorbed before or after the brackets are moved. Each modification is given by its
components and satisfies the law of a modification, for 2-morphisms between the two 1-morphisms.
With one object, these are the 2-unitors of a monoidal bicategory.

See more: schommer-pries-thesis-2d-extended-tqft p.300
See more: schommer-pries-thesis-2d-extended-tqft p.300
Convention: composites are in diagrammatic order. -/
structure TricategoryTwoUnitors where
  /-- The component of the left 2-unitor at two 1-morphisms. -/
  left {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    compHom comp (lApp leftUnitor A) (𝟙 B) ≅
      assocApp associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B)
  /-- The left 2-unitor is a modification. -/
  left_naturality {a b c : Obj} {A A' : Hom a b} {B B' : Hom b c} (f : A ⟶ A') (g : B ⟶ B') :
    compHom comp (compHom comp (idHom id a) f) g ◁ (left A' B').hom ≫
        (pasteNat (assocNat associator (idHom id a) f g) (lNat leftUnitor (compHom comp f g))).hom =
      (compNat comp (lNat leftUnitor f) (idNat g)).hom ≫ (left A B).hom ▷ compHom comp f g
  /-- The component of the middle 2-unitor at two 1-morphisms. -/
  middle {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    compHom comp (rApp rightUnitor A) (𝟙 B) ≅
      assocApp associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B)
  /-- The middle 2-unitor is a modification. -/
  middle_naturality {a b c : Obj} {A A' : Hom a b} {B B' : Hom b c} (f : A ⟶ A') (g : B ⟶ B') :
    compHom comp (compHom comp f (idHom id b)) g ◁ (middle A' B').hom ≫
        (pasteNat (assocNat associator f (idHom id b) g)
          (compNat comp (idNat f) (lNat leftUnitor g))).hom =
      (compNat comp (rNat rightUnitor f) (idNat g)).hom ≫ (middle A B).hom ▷ compHom comp f g
  /-- The component of the right 2-unitor at two 1-morphisms. -/
  right {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    rApp rightUnitor (compObj comp A B) ≅
      assocApp associator A B (idObj id c) ≫ compHom comp (𝟙 A) (rApp rightUnitor B)
  /-- The right 2-unitor is a modification. -/
  right_naturality {a b c : Obj} {A A' : Hom a b} {B B' : Hom b c} (f : A ⟶ A') (g : B ⟶ B') :
    compHom comp (compHom comp f g) (idHom id c) ◁ (right A' B').hom ≫
        (pasteNat (assocNat associator f g (idHom id c))
          (compNat comp (idNat f) (rNat rightUnitor g))).hom =
      (rNat rightUnitor (compHom comp f g)).hom ≫ (right A B).hom ▷ compHom comp f g

end

namespace HomBicategory

/-- The 2-unitors of the tricategory of a dicategory object `C`. An identity beside or between two
1-cells `D` and `F` can be absorbed by one of them or by their composite, and `C` has isomorphisms
of 2-cells over the associator between the two ways. The 2-unitors are the 3-morphisms that they
give.

See more: bdh-conformal-nets-iv p.5 -/
def twoUnitors {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) :
    TricategoryTwoUnitors (associator C) (leftUnitor C) (rightUnitor C) where
  left D F := (besideId (leftOne D) F ≪≫
    sideCell (assocTight (idOne C _) D F) (idExpandL D F) (isOver_idExpandL D F) :)
  left_naturality f g := commutes_left f g
  middle D F := (besideId (rightOne D) F ≪≫
    sideCell (assocTight D (idOne C _) F) (flip D F) (isOver_flip D F) ≪≫
      whiskerLeftIso _ (idBeside D (leftOne F)).symm :)
  middle_naturality f g := commutes_middle f g
  right D F := (sideCell (assocTight D F (idOne C _)) (idExpandR D F) (isOver_idExpandR D F) ≪≫
    whiskerLeftIso _ (idBeside D (rightOne F)).symm :)
  right_naturality f g := commutes_right f g

end HomBicategory

end StatementNotions
