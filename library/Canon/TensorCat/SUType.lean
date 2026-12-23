/-
Rigid C*-tensor categories and categories of SU(d)-type.
-/
import Canon.Comodule.Monoidal
import Canon.QuantumGroup.OqSL
import Canon.TensorCat.CStarPositive
import Canon.TensorCat.Categorification
import Canon.TensorCat.Grothendieck

/-!
# Categories of `SU(d)`-type

A rigid C*-tensor category has the fusion rules of the compact group `SU(d)` when its fusion
ring is isomorphic to the representation ring of `SU(d)` by an isomorphism that matches the
simple objects with the irreducible representations.

## Main definitions

* `TensorCat.IsSUType d C`: `C` is a rigid C*-tensor category of `SU(d)`-type.

The laws of a rigid C*-tensor category with simple unit object, which the definition asks first,
are collected in the predicate `TensorCat.IsRigidCStar C`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory QuantumGroup

/-- A `ℂ`-linear monoidal category `C` with a dagger `f ↦ f†` is a **rigid C*-tensor category**
(with simple unit object) when

* `C` is a tensor category over `ℂ`: it is abelian, so that it has subobjects and finite direct
  sums, its spaces of morphisms are finite dimensional and its objects have finite length, the
  tensor product is bilinear on morphisms, every object has duals, and the endomorphisms of the
  unit object are the scalars;
* the dagger is positive, as the involution of a C*-category is: `f ∘ f† = 0` only for `f = 0`,
  and every `f† ∘ f` is `g† ∘ g` for an endomorphism `g` of the source of `f`;
* the dagger commutes with the tensor product, `(f ⊗ g)† = f† ⊗ g†`, and the associativity
  isomorphisms and the two unit isomorphisms are unitary: their daggers are their inverses.

The pentagon and triangle identities and the naturality of these isomorphisms are laws of
Mathlib's monoidal categories, in which the two unit isomorphisms of the unit object agree.

Norms are not data. In a rigid C*-tensor category with simple unit object the spaces of
morphisms are finite dimensional and the objects are finite direct sums of simple objects, so
that it is abelian with objects of finite length, as asked here; on finite-dimensional spaces of
morphisms a positive dagger determines the norms. The simplicity of the unit object is asked as
`End 𝟙 = ℂ`. -/
def IsRigidCStar (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] : Prop :=
  IsTensor ℂ C ∧ (∀ ⦃X Y : C⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0) ∧ IsCStarPositive C ∧
    (∀ ⦃W X Y Z : C⦄ (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g) ∧
    (∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv) ∧
    (∀ X : C, dagger (λ_ X).hom = (λ_ X).inv) ∧ ∀ X : C, dagger (ρ_ X).hom = (ρ_ X).inv

/-- A `ℂ`-linear monoidal category `C` with a dagger is **of `SU(d)`-type**, a
C*-categorification of the representation ring of `SU(d)`, when it is a rigid C*-tensor category
and some ring isomorphism between the representation ring of `SU(d)` and the fusion ring of `C`
maps the set of classes of the irreducible representations onto the set of classes of the simple
objects of `C`. So `C` has the fusion rules of the representations of `SU(d)`. This is a
property of `C`: no isomorphism is chosen.

The fusion ring of `C` is its Grothendieck ring, of which the classes of the simple objects are
a basis, with the product of the tensor product. The representation ring of `SU(d)` is that of
the algebraic group `SL_d`: the Grothendieck ring of the finite-dimensional comodules over the
coordinate ring of `SL_d`, which is `O_q(SL_d)` at `q = 1`.

The laws of a rigid C*-tensor category are those of `TensorCat.IsRigidCStar`; semisimplicity comes
with the isomorphism, in `TensorCat.IsSemisimpleCategorification`.

See more: jordans-sl-n-type p.5
See more: jordans-sl-n-type p.2
Convention: no norms, a positive involution fixing them; simple unit is `End 𝟙 = ℂ`; abelian of finite length is asked, as rigid C*-categories with simple unit are semisimple, Hom-finite; the representation ring is `SL_d`'s, where the isomorphism starts (the source's inverse); `d = 0` is `1`. -/
def IsSUType (d : ℕ) (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] : Prop :=
  IsRigidCStar C ∧
    ∃ i : GrothendieckRing (FDComod ℂ (OqSL ℂ 1 d).1) ≃+* GrothendieckRing C,
      IsSemisimpleCategorification ℂ C (GrothendieckRing.simpleClasses (FDComod ℂ (OqSL ℂ 1 d).1)) i

end TensorCat
