/-
Modularizable pre-modular categories.
-/
import Canon.TensorCat.Modular
import Mathlib.CategoryTheory.Retract

/-!
# Modularizable categories

A pre-modular category over a field is modularizable when it has a dominant linear ribbon
functor to a modular category; the functor, with its target, is a modularization.  Here the
simple objects of a pre-modular category are split: their endomorphisms are the scalars.

## Main definitions

* `TensorCat.IsModularization k θ θ' F`: the braided monoidal functor `F`, from a category
  with the ribbon structure `θ` to a category with the ribbon structure `θ'`, is a
  modularization.
* `TensorCat.IsModularizable k θ`: the category with the ribbon structure `θ` has a
  modularization.
-/

universe w v' v u' u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A braided monoidal functor `F : C ⥤ D` between `k`-linear braided monoidal categories with
duals and automorphisms `θ` of the identity functor of `C` and `θ'` of that of `D` is a
*modularization* of `C` when

* `C` with `θ` is a pre-modular category in which the endomorphisms of every simple object are
  the scalars;
* `D` with `θ'` is a modular category in which the endomorphisms of every simple object are
  the scalars;
* `F` is additive and `k`-linear;
* `F` is a ribbon functor: it carries the twist `θ` to the twist `θ'`;
* `F` is dominant: every object of `D` is a retract of `F X` for some object `X` of `C`. -/
def IsModularization {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] (θ : 𝟭 C ≅ 𝟭 C)
    (θ' : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D) [F.Braided] : Prop :=
  (IsPremodular k θ ∧ ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) ∧
    (IsModular k θ' ∧ ∀ Y : D, Simple Y → Function.Bijective (algebraMap k (End Y))) ∧
    (∃ _ : F.Additive, F.Linear k) ∧ IsRibbonFunctor F θ θ' ∧
    ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))

/-- A `k`-linear braided monoidal category `C` with duals and an automorphism `θ` of the
identity functor is *modularizable* when it has a modularization: a braided monoidal functor
`F : C ⥤ D` to a `k`-linear braided monoidal category `D` with duals and an automorphism `θ'`
of its identity functor such that `C` with `θ` is pre-modular, `D` with `θ'` is modular, the
endomorphisms of every simple object of `C` and of `D` are the scalars, `F` is `k`-linear and
carries `θ` to `θ'`, and every object of `D` is a direct summand, in the form of a retract, of
`F X` for some object `X` of `C`.

Convention: a pre-modular category is `TensorCat.IsPremodular` together with the condition that `k → End X`, `a ↦ a • 𝟙`, is a bijection for every simple object `X`; a direct summand is a retract, the same in a category where idempotents split; the category `D` is taken in the universes of `C`, which loses nothing, since a modular category receiving a dominant functor from `C` has a copy there.

See more: standard textbooks -/
def IsModularizable (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
    (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : RightRigidCategory D)
    (θ' : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D) (_ : F.Braided), IsModularization k θ θ' F

end TensorCat
