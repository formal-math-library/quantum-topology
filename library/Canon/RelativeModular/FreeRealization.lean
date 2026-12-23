/-
Free realisations of an abelian group by objects of a ribbon category.
-/
import Canon.ModifiedTrace
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.OrderOfElement

/-!
# Free realisations of an abelian group

The simple objects of a category of weight modules come in families that differ by one-dimensional
modules. These modules are a realisation of an abelian group `Z`: there is one, `ε t`, for each
element `t` of `Z`, their tensor products are the sums in `Z`, their double braidings and their
twists are identities, and their dimension is `1`. So `Z` acts on the isomorphism classes of simple
objects, and the realisation is free when this action is.

## Main definitions

* `RelativeModular.IsFreeRealization k θ ε`: the objects `ε t` are a free realisation.
-/

namespace RelativeModular

open CategoryTheory Limits MonoidalCategory

/-- The objects `ε t` of a `k`-linear ribbon category with the twist `θ`, for `t` in the abelian
group `Z`, are a *free realisation* of `Z` when

* they are the values of a monoidal functor on `Z`, so that `ε 0` is the unit object and `ε s ⊗ ε t`
  is `ε (s + t)`;
* they are a commutative set, which means that their double braidings and their twists are
  identities;
* the dimension of `ε t` is `1`;
* for `t ≠ 0` no object `V` is isomorphic to `V ⊗ ε t`.

The scalars `k` are the endomorphisms of the unit object, and an object is simple when its
endomorphisms are the scalars.

The last condition cannot be meant for zero objects, nor for direct sums if `t` has finite order:
the sum of the objects `ε s`, `s` a multiple of `t`, is isomorphic to its product with `ε t`. So it
is asked of the objects that are not zero, and of the simple ones among them if `t` has finite
order.

See more: costantino-geer-patureau-surgery-non-semisimple p.23
Convention: equality of objects is a coherent isomorphism, that is, `ε` is a monoidal functor; freeness, as we formalise it, leaves out only the cases where it fails by direct sums, which a literal reading would include: zero objects and, for `t` of finite order, objects that are not simple. -/
structure IsFreeRealization (k : Type*) [CommRing k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {Z : Type*} [AddCommGroup Z] (ε : Z → C) : Prop where
  /-- The automorphism `θ` is a ribbon structure. -/
  ribbon : TensorCat.IsRibbon θ
  /-- The endomorphisms of the unit object are the scalars. -/
  unit_simple : ModifiedTrace.IsSimple k (𝟙_ C)
  /-- The objects `ε t` are the values of a monoidal functor on the discrete monoidal category of
  the group `Z`. -/
  monoidal : Nonempty (Discrete.functor ε).Monoidal
  /-- The double braidings are identities. -/
  braiding_braiding : ∀ s t, (β_ (ε s) (ε t)).hom ≫ (β_ (ε t) (ε s)).hom = 𝟙 (ε s ⊗ ε t)
  /-- The twists are identities. -/
  twist_eq : ∀ t, θ.hom.app (ε t) = 𝟙 (ε t)
  /-- The objects `ε t` have dimension `1`. -/
  dim_eq : ∀ t, TensorCat.ribbonDim θ (ε t) = 𝟙 (𝟙_ C)
  /-- For `t ≠ 0` no object `V` is isomorphic to `V ⊗ ε t`, apart from zero objects and, if `t` has
  finite order, from objects that are not simple. -/
  isEmpty_iso : ∀ t, t ≠ 0 → ∀ V : C, ¬IsZero V →
    (IsOfFinAddOrder t → ModifiedTrace.IsSimple k V) → IsEmpty (V ⊗ ε t ≅ V)

end RelativeModular
