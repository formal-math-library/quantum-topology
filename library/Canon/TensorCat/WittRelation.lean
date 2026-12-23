import Canon.TensorCat.Centralizer
import Canon.TensorCat.Deligne
import Canon.TensorCat.FusionCenter
import Canon.TensorCat.ProdBraided
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Witt relation by Drinfeld centres

Over an algebraically closed field of characteristic zero, two non-degenerate braided fusion
categories `C` and `D` are related when the Deligne product `C ⊠ D^rev` of `C` and of `D` with the
reversed braiding is the Drinfeld centre of a fusion category.  This is Witt equivalence, which is
defined by braided equivalences `C ⊠ Z(A₁) ≃ D ⊠ Z(A₂)`
(`TensorCat.IsNondegenerateWittEquivalent`); the two descriptions agree by
`FurtherNotions.isWittRelated_iff_isNondegenerateWittEquivalent`.

* `TensorCat.IsWittRelated k C D`: a Deligne product of `C` and of `D` with the reversed
  braiding is braided equivalent to the Drinfeld centre of a fusion category.
-/

universe w v u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The braided `k`-linear monoidal categories `C` and `D` are related, `C ~ D`, when they are
non-degenerate braided fusion categories and there is a fusion category `A` over `k` such that
`C ⊠ D^rev` is equivalent to the Drinfeld centre of `A` as a braided fusion category.  Here
`D^rev` is `D` with the braiding `c^rev_{X,Y} = (c_{Y,X})⁻¹` (Mathlib's
`CategoryTheory.reverseBraiding`), and `C ⊠ D^rev` is a Deligne product with the product braiding.

As in the sources the field is algebraically closed of characteristic zero.  So the simple
objects of a fusion category have endomorphism ring `k`, `IsDeligneProduct` exhibits Deligne's
tensor product, and the relation is Witt equivalence: `C ⊠ D^rev ≃ Z(A)` for some `A` exactly
when `C ⊠ Z(A₁) ≃ D ⊠ Z(A₂)` for some `A₁`, `A₂`
(`FurtherNotions.isWittRelated_iff_isNondegenerateWittEquivalent`).

Convention: `k` algebraically closed of characteristic 0, where this criterion and the form `C ⊠ Z(A₁) ≃ D ⊠ Z(A₂)` define one relation (proved in the tests); false unless both are non-degenerate braided fusion categories; the product's objects are in the larger of the three universes.

See more: dmno-witt-group-non p.26
See more: rowell-wang-math-tqc p.41 -/
def IsWittRelated (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] : Prop :=
  IsFusion k C ∧ IsFusion k D ∧ HasTrivialMugerCenter C ∧ HasTrivialMugerCenter D ∧
    ∃ (P : Type (max u₁ u₂ (v + 1))) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (T : C × D ⥤ P) (_ : T.Monoidal),
      IsDeligneProduct k T ∧ (letI := reverseBraiding D; IsProdBraided T) ∧ IsFusionCenter k P

end TensorCat
