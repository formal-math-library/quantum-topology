/-
Morita equivalence of spherical fusion categories, through their Drinfeld centres.
-/
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor
import Canon.TensorCat.SphericalFusion

/-!
# Morita equivalence of spherical fusion categories

* `TensorCat.SphericalFusion.IsMoritaEquivalent k C D`: `C` and `D` are spherical fusion
  categories over `k`, and their Drinfeld centres are equivalent as braided tensor categories.

The Drinfeld centre is `TensorCat.DrinfeldCenter`, with the `k`-linear structure that it
inherits (`TensorCat.DrinfeldCenter.IsInherited`), and an equivalence of braided tensor
categories is a braided monoidal functor that is `k`-linear and an equivalence of categories,
as in `TensorCat.IsBraidedEquivalent`.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace SphericalFusion

/-- Two `k`-linear monoidal categories `C` and `D` with duals and pivotal structures are Morita
equivalent, as spherical fusion categories, when both are spherical fusion categories over `k`
and their Drinfeld centres `Z(C)` and `Z(D)` are equivalent as braided tensor categories: for
additive and `k`-linear structures of the two centres that are inherited from `C` and from `D`
(sums and scalar multiples of morphisms of a centre are those of the underlying morphisms),
some braided monoidal functor `Z(C) ⥤ Z(D)` is `k`-linear and an equivalence of categories.

Convention: half-braidings are isomorphisms `Z ⊗ X ≅ X ⊗ Z`, the inverses of the page's, which reverses both braidings and keeps the relation; the centres carry their inherited linear structures, unique for fusion categories; outside spherical fusion categories the relation is false.

See more: rowell-wang-math-tqc p.37 -/
def IsMoritaEquivalent (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [RightRigidCategory D] [PivotalCategoryB D] : Prop :=
  IsSphericalFusion k C ∧ IsSphericalFusion k D ∧
    ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C))
      (_ : Preadditive (DrinfeldCenter D)) (_ : Linear k (DrinfeldCenter D)),
      DrinfeldCenter.IsInherited k C ∧ DrinfeldCenter.IsInherited k D ∧
        IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D)

end SphericalFusion

end TensorCat
