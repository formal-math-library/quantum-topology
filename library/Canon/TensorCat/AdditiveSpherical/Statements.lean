import Canon.TensorCat.AdditiveSpherical
import Canon.TensorCat.QuotientPivotal

/-!
# The non-degenerate quotient of an additive spherical category

Barrett and Westbury, Theorem 2.9: in an additive spherical category the morphisms `f : X ⟶ Y`
with `leftTrace (f ≫ g) = 0` for all `g : Y ⟶ X` form a tensor ideal, and the quotient by this
ideal, with the structure induced from the category, is a non-degenerate additive spherical
category.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- **Barrett–Westbury, Theorem 2.9.** Let `C` be an additive spherical category over the field
`k`, a rigid linear monoidal category with a pivotal structure. The morphisms `f : X ⟶ Y` whose
left trace pairing with every `g : Y ⟶ X` vanishes are the members of a tensor ideal `J` of
`C`, and the quotient of `C` by `J`, with its induced linear, monoidal, rigid and pivotal
structure, is an additive spherical category over `k` that is non-degenerate.

Catalogue: qt-thm-quotient-by-negligible-morphisms
First proved or stated (we believe): Barrett, Westbury (1993), Spherical categories. -/
theorem exists_tensorIdeal_quotient_isNonDegenerate (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] :
    ∃ J : TensorIdeal k C,
      (∀ (X Y : C) (f : X ⟶ Y),
        f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) ∧
      IsAdditiveSpherical k J.Quotient ∧ IsNonDegenerate J.Quotient :=
  sorry

end CategoryTheory
