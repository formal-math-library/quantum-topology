/-
Frobenius algebras over a pair of commutative algebras, and their bimodules.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.TensorCat.FRS.MoritaEquivalence

/-!
# Frobenius algebras over a pair of commutative algebras

The labels of domain walls between the phases of two commutative algebras `A` and `B` of a
braided category: Frobenius algebras with compatible actions of `A` from the left and of `B` from
the right, `A` crossing over and `B` under.

* `TensorCat.IsBimoduleOverPair f g P`: bimodules over `(A, B)` between two algebras on which `A`
  and `B` act.
* `TensorCat.FrobeniusAlgebraOver A B`: Frobenius algebras over `(A, B)`.
* `TensorCat.FrobeniusAlgebraOver.IsBimoduleOver F G P`: bimodules over `(A, B)` between these.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- Let `F` and `G` be algebras over `(A, B)`, with the actions `f` and `g` of `A` and `B`.  An
`F`–`G`-bimodule is a **bimodule over `(A, B)`** when the action of `A` through `F` from the left
agrees with that through `G` from the right, `A` moved over the module, and the action of `B`
through `G` from the right agrees with that through `F` from the left, `B` moved under it.

See more: kmrs-domain-walls-between p.11
Convention: `β_ X Y` carries `X` over `Y`; the condition is stated for all algebras with actions of `A` and `B`, as it does not use that these commute with the multiplication. -/
def IsBimoduleOverPair {A B F G X : E} [MonObj A] [MonObj B] [MonObj F] [MonObj G]
    (f : BimoduleStructure A B F) (g : BimoduleStructure A B G) (P : BimoduleStructure F G X) :
    Prop :=
  ((ρ_ A).inv ≫ A ◁ η[F] ≫ f.actLeft) ▷ X ≫ P.actLeft =
      (β_ A X).hom ≫ X ◁ ((ρ_ A).inv ≫ A ◁ η[G] ≫ g.actLeft) ≫ P.actRight ∧
    X ◁ ((λ_ B).inv ≫ η[G] ▷ B ≫ g.actRight) ≫ P.actRight =
      (β_ X B).hom ≫ ((λ_ B).inv ≫ η[F] ▷ B ≫ f.actRight) ▷ X ≫ P.actLeft

/-- A **Frobenius algebra over `(A, B)`**: a Frobenius algebra `F` that is an `A`–`B`-bimodule
whose actions commute with the multiplication: acting on a product is acting on the nearer factor,
and also on the other one after moving `A` over, and `B` under, the factor between.

See more: kmrs-domain-walls-between p.10; kmrs-domain-walls-between p.11
Convention: `β_ X Y` carries `X` over `Y`; the compatibility with the comultiplication, which follows by the Frobenius property, is not repeated; symmetry and Δ-separability are separate properties. -/
structure FrobeniusAlgebraOver (A B : E) [MonObj A] [MonObj B] where
  /-- The underlying object. -/
  obj : E
  [frobenius : FrobeniusObj obj]
  /-- The actions of `A` and of `B`. -/
  bimodule : BimoduleStructure A B obj
  actLeft_mul : A ◁ μ[obj] ≫ bimodule.actLeft =
    (α_ A obj obj).inv ≫ bimodule.actLeft ▷ obj ≫ μ[obj]
  actLeft_mul_braiding : bimodule.actLeft ▷ obj ≫ μ[obj] =
    (β_ A obj).hom ▷ obj ≫ (α_ obj A obj).hom ≫ obj ◁ bimodule.actLeft ≫ μ[obj]
  actRight_mul : μ[obj] ▷ B ≫ bimodule.actRight =
    (α_ obj obj B).hom ≫ obj ◁ bimodule.actRight ≫ μ[obj]
  actRight_mul_braiding : bimodule.actRight ▷ obj ≫ μ[obj] =
    (α_ obj B obj).hom ≫ obj ◁ ((β_ obj B).inv ≫ bimodule.actRight) ≫ μ[obj]

namespace FrobeniusAlgebraOver

variable {A B : E} [MonObj A] [MonObj B]

/-- The underlying object of a Frobenius algebra over `(A, B)` is a Frobenius algebra.

See more: kmrs-domain-walls-between p.10 -/
instance instFrobeniusObj (F : FrobeniusAlgebraOver A B) : FrobeniusObj F.obj :=
  F.frobenius

/-- A bimodule between two Frobenius algebras over `(A, B)`, the labels of surface defects, is a
**bimodule over `(A, B)`**, the label of a line between them, when it is one for their actions of
`A` and `B`: `TensorCat.IsBimoduleOverPair`, which takes any two algebras over `(A, B)`.

See more: kmrs-domain-walls-between p.11; kmrs-domain-walls-between p.16 -/
def IsBimoduleOver (F G : FrobeniusAlgebraOver A B) {X : E}
    (P : BimoduleStructure F.obj G.obj X) : Prop :=
  IsBimoduleOverPair F.bimodule G.bimodule P

end FrobeniusAlgebraOver

end TensorCat
