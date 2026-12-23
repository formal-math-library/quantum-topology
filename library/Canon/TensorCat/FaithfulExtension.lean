/-
Extensions of a tensor category by a group, through faithful gradings.
-/
import Canon.TensorCat.Graded

/-!
# Extensions by a group with faithful grading

A `G`-extension of a fusion category `D` is a pair of a fusion category `C` and a faithful
grading of `C` by the group `G` such that the component of the neutral element is equivalent
to `D` as a tensor category.

`TensorCat.IsFaithfulExtension k γ D` says that the pair of `C` and the grading `γ` is a
`G`-extension of `D`. The grading is a given datum: the same category can be an extension of
the same `D` through several gradings.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w' w v₁ v₂ u₁ u₂

/-- The `k`-linear monoidal category `C` together with its grading `γ` by the group `G` is a
`G`-extension of `D` when `γ` is faithful, every component `C_g` having a non-zero object, and
the trivial component `C_e`, a full monoidal subcategory of `C`, is tensor equivalent to `D`.

Convention: `C` and `D` are any `k`-linear monoidal categories and `G` any group; that `G` is finite and that `C` and `D` are fusion categories is left to the place of use. The neutral element `e` of `G` is written `1`. The equivalence of `C_e` with `D` is required to exist and is not part of the datum.

See more: eno-weakly-group-theoretical p.3
See more: eno-weakly-group-theoretical p.3 -/
def IsFaithfulExtension (k : Type w') [Field k] {G : Type w} [Group G]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (γ : Grading G C)
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    Prop :=
  γ.IsFaithful ∧ IsTensorEquivalent k D (γ.component 1).FullSubcategory

end TensorCat
