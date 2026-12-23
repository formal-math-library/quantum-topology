/-
Equivalence of braided linear monoidal categories with twists (ribbon equivalence).
-/
import Canon.TensorCat.Functor
import Canon.TensorCat.Ribbon

/-!
# Ribbon equivalence

Ribbon categories are compared by braided tensor equivalences that also respect the twists.

* `TensorCat.IsRibbonEquivalent k θ θ'`: `θ` and `θ'` are ribbon structures, and some braided
  tensor functor between the two categories is an equivalence and carries `θ` to `θ'`.

The twists are explicit arguments, automorphisms of the identity functors; that they are ribbon
structures (`TensorCat.IsRibbon`) is part of the relation.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ v₂ u₁ u₂

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- Two `k`-linear ribbon categories, given by their twists `θ` and `θ'`, are ribbon equivalent:
both `θ` and `θ'` are ribbon structures, that is, twists that commute with duals
(`TensorCat.IsRibbon`), and some braided tensor functor `F` from the first category to the second is
an equivalence of categories with `F (θ_X) = θ'_{F X}` for every object `X`.  Duals need not be
carried along: a monoidal functor preserves them up to isomorphism.

See more: rowell-wang-math-tqc p.40
See more: standard textbooks
Convention: the ribbon structures of both categories are arguments; that they are ribbon structures is part of the relation, which is false otherwise. -/
def IsRibbonEquivalent [RightRigidCategory C] [RightRigidCategory D] (θ : 𝟭 C ≅ 𝟭 C)
    (θ' : 𝟭 D ≅ 𝟭 D) : Prop :=
  IsRibbon θ ∧ IsRibbon θ' ∧
    ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor k F ∧ F.IsEquivalence ∧
      ∀ X : C, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)

end TensorCat
