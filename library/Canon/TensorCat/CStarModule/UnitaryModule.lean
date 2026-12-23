import Canon.TensorCat.Unitary.CStarTensor
import Canon.TensorCat.UnitaryEquivalence

/-!
# Unitary module categories by their C*-category

A unitary fusion category acts on a unitary module category by a `*`-functor with a unitary
associativity constraint. Here the category acted on is a semisimple C*-category, with complete
norms on its spaces of morphisms, and has finitely many simple objects. The class
`TensorCat.IsCStarModuleCategory` starts from finite abelian categories and asks for two positivity
laws in place of the norms.

## Main definitions

* `ComparisonTheorems.CStarModule.IsStarEquivalence F`: the functor `F` between `*`-categories is a
  `*`-equivalence.
* `ComparisonTheorems.CStarModule.IsUnitaryModuleCategory C M`: the `*`-category `M`, on which the unitary
  fusion category `C` acts, is a unitary module category.
-/

universe v₁ u₁ v₂ u₂

namespace ComparisonTheorems.CStarModule

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory

/-- A functor `F : C ⥤ D` between `*`-categories is a **`*`-equivalence** when it is a `*`-functor,
linear on morphisms with `F (f†) = (F f)†`, and has an inverse `*`-functor `G : D ⥤ C` up to unitary
isomorphisms: both composites of `F` and `G` are isomorphic to the identity functors by natural
isomorphisms `e` whose components satisfy `e† = e⁻¹`.

See more: reutter-uniqueness-unitary-structure p.5 -/
def IsStarEquivalence {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D]
    [DaggerCategory D] (F : C ⥤ D) : Prop :=
  (F.Additive ∧ F.Linear ℂ ∧ IsDaggerFunctor F) ∧
    ∃ G : D ⥤ C, (G.Additive ∧ G.Linear ℂ ∧ IsDaggerFunctor G) ∧
      (∃ e : F ⋙ G ≅ 𝟭 C, ∀ X, dagger (e.hom.app X) = e.inv.app X) ∧
        ∃ e : G ⋙ F ≅ 𝟭 D, ∀ Y, dagger (e.hom.app Y) = e.inv.app Y

/-- A `*`-category `M` on which the unitary fusion category `C` acts is a **unitary module
category** over `C` when

* `M` is a semisimple C*-category;
* it has finitely many simple objects up to isomorphism, that is, some finite list contains an
  isomorphic copy of every object whose endomorphisms are the scalars;
* the action is a `*`-functor: it is bilinear on morphisms, and `(f ⊙ g)† = f† ⊙ g†`;
* the unit object of `C` acts by a `*`-equivalence from `M` to itself;
* the associativity constraint `(c ⊗ c') ⊙ m ≅ c ⊙ (c' ⊙ m)` is unitary.

Nothing is asked of the unit constraint `𝟙 ⊙ m ≅ m`.

See more: reutter-uniqueness-unitary-structure p.7
Convention: an action is Mathlib's, which has a unit constraint among its data; the source leaves it out, as it can be recovered from the associativity constraint when the unit object acts by an equivalence. -/
structure IsUnitaryModuleCategory (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] (M : Type u₂)
    [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M] [MonoidalLeftAction C M] :
    Prop where
  isSemisimpleCStarCategory : IsSemisimpleCStarCategory M
  finite_simples : ∃ (n : ℕ) (S : Fin n → M), ∀ X : M,
    Function.Bijective (algebraMap ℂ (End X)) → ∃ i, Nonempty (X ≅ S i)
  actionLinear : ActionLinear ℂ C M
  dagger_actionHom {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g
  isStarEquivalence_unit : IsStarEquivalence (actionLeft M (𝟙_ C))
  dagger_actionAssocIso (c c' : C) (m : M) : dagger (αₗ c c' m).hom = (αₗ c c' m).inv

end ComparisonTheorems.CStarModule
