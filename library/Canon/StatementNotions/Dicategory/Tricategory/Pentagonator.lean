/-
Pentagonators of tricategories, and the one of the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.PentagonatorLaws

/-!
# The pentagonator of the tricategory of a dicategory object

In a tricategory, the associators move the brackets of a fourfold composite from the left to the
right in three steps or in two. A pentagonator compares the two ways, naturally in 2-morphisms. This
file defines the one for the associators of a dicategory object.

## Main definitions

* `StatementNotions.TricategoryPentagonator`: the pentagonators for the associators of a tricategory.
* `StatementNotions.HomBicategory.pentagonator C`: the one of a dicategory object `C`.
-/

universe w v u u₀

noncomputable section

open CategoryTheory FieldTheoryResults
open CategoryTheory.Bicategory hiding pasteNat idNat
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

section

open AlgebraicTricategory

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  (associator : ∀ a b c d : Obj, assocSource comp a b c d ≌ assocTarget comp a b c d)

/-- A **pentagonator** for the associators of a tricategory with composition functors `comp`: an
invertible modification between the two composites of associators that move the brackets of a
fourfold composite from the left to the right. It is given by its components and satisfies the law
of a modification, for 2-morphisms between the four 1-morphisms. With one object, this is a
pentagonator of a monoidal bicategory.

See more: schommer-pries-thesis-2d-extended-tqft p.298
See more: schommer-pries-thesis-2d-extended-tqft p.288
See more: schommer-pries-thesis-2d-extended-tqft p.298
Convention: composites are in diagrammatic order. -/
structure TricategoryPentagonator where
  /-- The component at four 1-morphisms, from the composite of three associators to that of two. -/
  app {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e) :
    compHom comp (assocApp associator A B C) (𝟙 D) ≫ assocApp associator A (compObj comp B C) D ≫
        compHom comp (𝟙 A) (assocApp associator B C D) ≅
      assocApp associator (compObj comp A B) C D ≫ assocApp associator A B (compObj comp C D)
  /-- The components form a modification. -/
  naturality {a b c d e : Obj} {A A' : Hom a b} {B B' : Hom b c} {C C' : Hom c d} {D D' : Hom d e}
      (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    compHom comp (compHom comp (compHom comp f g) h) k ◁ (app A' B' C' D').hom ≫
        (pasteNat (assocNat associator (compHom comp f g) h k)
          (assocNat associator f g (compHom comp h k))).hom =
      (pasteNat (compNat comp (assocNat associator f g h) (idNat k))
          (pasteNat (assocNat associator f (compHom comp g h) k)
            (compNat comp (idNat f) (assocNat associator g h k)))).hom ≫
        (app A B C D).hom ▷ compHom comp f (compHom comp g (compHom comp h k))

end

namespace HomBicategory

/-- The pentagonator of the tricategory of a dicategory object `C`. From the left to the right, the
brackets of a fourfold composite are moved by three associators or by two. Both are companions of
one isomorphism of 1-cells, by the pentagon identity of the associator of 1-cells, and the
pentagonator compares them as such.

See more: bdh-conformal-nets-iv p.5 -/
def pentagonator {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) :
    TricategoryPentagonator (associator C) where
  app A B D E := ((Companionship.threeAssociators A B D E).compare
    (Companionship.twoAssociators A B D E) (assocTight_pentagon A B D E) :)
  naturality f g h k := pentagonator_naturality f g h k

end HomBicategory

end StatementNotions
