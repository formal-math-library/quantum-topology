/-
Exact pairs of a tensor functor and a module category.
-/
import Canon.TensorCat.FaithfulModule
import Canon.Lemmas.TensorCat.MoritaRestrict

/-!
# Exact pairs

Let `F : C ⥤ D` be a tensor functor between multitensor categories and let `M` be an exact
faithful module category over `D`.  Through `F` the category `C` acts on `M`, by
`c ⊙ₗ m = F.obj c ⊙ₗ m`; with this action `M` is written `TensorCat.RestrictAlong F M`.  It is a
module category over `C`, which need not be exact: when `C` is the category of vector spaces
and `M = D`, it is exact only for semisimple `D`.

* `TensorCat.IsExactPair k F M`: the pair `(F, M)` is exact, that is, `M` is an exact faithful
  module category over `D` and, with `C` acting through `F`, an exact module category over `C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ v₃ u₃

/-- The pair `(F, M)` of a tensor functor `F : C ⥤ D` between multitensor categories and a
module category `M` over `D` is an exact pair when `M` is an exact module category over `D`, is
faithful over `D`, and is an exact module category over `C` for the action of `C` through `F`,
in which an object `c` of `C` acts on `M` as `F.obj c` does: for every projective object `P` of
`C` and every object `m` of `M` the object `F.obj P ⊙ₗ m` is projective.

See more: egno-tensor-categories p.187
See more: egno-tensor-categories p.187
Convention: `C` is any `k`-linear monoidal category, `D` any multitensor category and `F` any monoidal functor, where the source takes finite multitensor categories and a tensor functor, which is exact, faithful and linear; the last condition then contains that the action through `F` makes `M` a module category over `C`, which holds for every tensor functor. -/
structure IsExactPair (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsMultitensor k D] (F : C ⥤ D) [F.Monoidal]
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction D M] :
    Prop where
  /-- `M` is an exact module category over `D`. -/
  isExactModuleCategory : IsExactModuleCategory k D M
  /-- The module category `M` over `D` is faithful. -/
  isFaithfulModule : IsFaithfulModule k D M
  /-- With `C` acting through `F`, `M` is an exact module category over `C`. -/
  isExactModuleCategory_restrictAlong : IsExactModuleCategory k C (RestrictAlong F M)

end TensorCat
