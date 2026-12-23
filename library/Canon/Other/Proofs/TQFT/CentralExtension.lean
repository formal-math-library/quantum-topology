import Canon.Other.Proofs.TQFT.BordismCategory
import Mathlib.CategoryTheory.Endomorphism

/-!
# Central extensions of the bordism category

Topological field theories with an anomaly are honest symmetric monoidal functors on a central
extension of the bordism category: a symmetric monoidal category over `Bord d` in which the lifts
of a bordism form a torsor over an abelian group of weights, acting through the monoidal unit.

## Main definitions

* `Canon.Bord.CentralExtension A d`, with `CentralExtension.shift`: the change of weight of a
  morphism.
-/

noncomputable section

namespace Canon.Bord

open CategoryTheory MonoidalCategory

/-- A central extension of the bordism category by an abelian group `A`: a symmetric monoidal
category with a symmetric monoidal forgetful functor to `Bord d`, onto on objects and full, and a
homomorphism from `A` into the endomorphisms of the unit object, such
that two lifts of one bordism differ by exactly one element of `A`, which acts by tensoring with its
endomorphism of the unit.


-/
structure CentralExtension (A : Type*) [AddCommGroup A] (d : ℕ) where
  /-- The objects, closed manifolds with their additional structure. -/
  Obj : Type 1
  /-- The category of bordisms with additional structure. -/
  [category : Category.{1} Obj]
  /-- Disjoint union of decorated manifolds and bordisms. -/
  [monoidal : MonoidalCategory Obj]
  /-- The exchange of the two sides of a disjoint union. -/
  [symmetric : SymmetricCategory Obj]
  /-- The functor that forgets the additional structure. -/
  forget : Obj ⥤ Bord d
  /-- The forgetful functor respects disjoint unions and exchanges. -/
  [braided : forget.Braided]
  /-- The endomorphism of the empty manifold of a given weight. -/
  weight : Multiplicative A →* End (𝟙_ Obj)
  /-- Every manifold carries the additional structure. -/
  forget_obj_surjective : Function.Surjective forget.obj
  /-- Every bordism between decorated manifolds lifts. -/
  forget_map_surjective : ∀ {X Y : Obj} (f : forget.obj X ⟶ forget.obj Y),
    ∃ g : X ⟶ Y, forget.map g = f
  /-- Two lifts of one bordism differ by exactly one weight. -/
  existsUnique_weight : ∀ {X Y : Obj} (f g : X ⟶ Y), forget.map f = forget.map g →
    ∃! a : A, (λ_ X).inv ≫ (weight (.ofAdd a) ⊗ₘ f) ≫ (λ_ Y).hom = g

namespace CentralExtension

variable {A : Type*} [AddCommGroup A] {d : ℕ} (E : CentralExtension A d)

instance : Category.{1} E.Obj := E.category

instance : MonoidalCategory E.Obj := E.monoidal

instance : SymmetricCategory E.Obj := E.symmetric

instance : E.forget.Braided := E.braided

/-- The lift that differs from a given one by a given weight: the disjoint union with the empty
bordism of that weight.
-/
def shift (a : A) {X Y : E.Obj} (f : X ⟶ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ (E.weight (.ofAdd a) ⊗ₘ f) ≫ (λ_ Y).hom

end CentralExtension

end Canon.Bord

end
