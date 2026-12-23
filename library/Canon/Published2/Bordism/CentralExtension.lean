/-
Central extensions of the oriented bordism category.
-/
import Canon.Bordism.Monoidal

/-!
# Central extensions of the bordism category

The theories of Reshetikhin and Turaev respect the gluing of bordisms only up to scalars.  They are
honest functors on a larger category, a central extension of the bordism category: the bordisms
carry an additional structure, and the structures on one bordism form a torsor over an abelian
group.

## Main definitions

* `Published2.Bordism.CentralExtension m A`: the central extensions by the abelian group `A`.
-/

open BordismB CategoryTheory MonoidalCategory

namespace Published2.Bordism

/-- A **central extension of the oriented bordism category** by an abelian group `A`: a symmetric
monoidal category with a symmetric monoidal functor to the bordism category, the forgetful
functor, such that

* every closed oriented manifold lifts to an object, and every bordism between the manifolds of two
  objects lifts to a morphism between these objects;
* the group `A` acts on the morphisms through endomorphisms of the unit object which lie over the
  identity, and the lifts of a bordism to a morphism between two given objects are a torsor for
  this action.

See more: schommer-pries-invertible-tft p.60
See more: schommer-pries-invertible-tft p.62
Convention: closed oriented manifolds of any dimension `m` and bordisms of dimension `m + 1`, the source taking surfaces; the torsors are those of all bordisms, not only of the closed manifolds. -/
structure CentralExtension (m : ℕ) (A : Type*) [AddCommGroup A] where
  /-- The objects. -/
  Obj : Type 1
  /-- The category. -/
  [category : Category.{1} Obj]
  /-- The tensor product. -/
  [monoidalCategory : MonoidalCategory Obj]
  /-- The symmetry. -/
  [symmetricCategory : SymmetricCategory Obj]
  /-- The forgetful functor to the bordism category. -/
  forget : Obj ⥤ ClosedOrientedManifold m
  /-- The forgetful functor is symmetric monoidal. -/
  [braided : forget.Braided]
  /-- The elements of `A` as endomorphisms of the unit object. -/
  scalar : Multiplicative A →* End (𝟙_ Obj)
  /-- Every closed oriented manifold lifts to an object. -/
  surjective_obj : Function.Surjective forget.obj
  /-- Every bordism between the manifolds of two objects lifts to a morphism. -/
  surjective_map (X Y : Obj) :
    Function.Surjective (forget.map : (X ⟶ Y) → (forget.obj X ⟶ forget.obj Y))
  /-- The endomorphisms of the unit object lie over the identity. -/
  map_scalar (a : A) : forget.map (scalar (.ofAdd a)) = 𝟙 (forget.obj (𝟙_ Obj))
  /-- Two lifts of one bordism differ by exactly one element of `A`. -/
  existsUnique_scalar {X Y : Obj} (f g : X ⟶ Y) (h : forget.map f = forget.map g) :
    ∃! a : A, (scalar (.ofAdd a) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ g

end Published2.Bordism
