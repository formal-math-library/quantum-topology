/-
The morphism that a single coloured ribbon diagram gives in the category of coloured ribbon
diagrams over the square, after Cooke, Excision of skein categories and factorisation homology,
Definition 1.5.
-/
import Canon.RibbonGraph.Category

/-!
# The morphism of a ribbon diagram

A morphism of the category of coloured ribbon diagrams is a formal linear combination of
isomorphism classes of diagrams. A single diagram is the combination with one term and
coefficient `1`; the identities and the composites of the category are given through such
morphisms.

## Main definitions

* `RibbonGraphB.Diagram.hom`: the morphism given by one diagram.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

/-- The morphism from `A` to `B`, in the category of `C`-coloured ribbon diagrams over the square
with coefficients in `k`, that is given by one diagram `F` with bottom `A` and top `B`: the
linear combination of isomorphism classes of diagrams which has the class of `F` with
coefficient `1` and no other term. Isomorphic diagrams give the same morphism, and every morphism
of the category is a finite linear combination, with coefficients in `k`, of morphisms of this
kind.

See more: cooke-excision-skein-categories p.5
Convention: the surface is the square, as in `RibbonGraphB.RibbonCat`; a diagram is read as the linear combination with this one term and coefficient 1, as the source does when it calls a diagram of vertical ribbons the identity morphism and a stack of two diagrams their composite. -/
def Diagram.hom {A B : Boundary C} (F : Diagram A B) :
    @Quiver.Hom (RibbonCat k C) _ A B :=
  Finsupp.single (Quot.mk _ F) 1

end RibbonGraphB

end
