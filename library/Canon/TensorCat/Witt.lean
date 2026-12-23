import Canon.TensorCat.Basic
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor
import Canon.TensorCat.ProdBraided
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Witt equivalence of braided fusion categories

Two non-degenerate braided fusion categories `C` and `D` over an algebraically closed field are
Witt equivalent when, for some fusion categories `A₁` and `A₂`, the Deligne products
`C ⊠ Z(A₁)` and `D ⊠ Z(A₂)` with the Drinfeld centres of `A₁` and `A₂` are braided equivalent.
The classes of this relation form the Witt group, in which the Drinfeld centres are the trivial
class.

## Main definitions

* `TensorCat.IsWittEquivalent k C D`: the braided fusion categories `C` and `D` over the
  algebraically closed field `k` are Witt equivalent.
-/

universe w v u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The braided `k`-linear monoidal category `P` is a Deligne product of the braided category
`C` and the Drinfeld centre of a fusion category: for some fusion category `A` over `k`, and
for the additive and `k`-linear structure of its Drinfeld centre `Z(A)` that is inherited from
`A` (sums and scalar multiples of morphisms of the centre are those of `A`), there is a
monoidal functor `T : C × Z(A) ⥤ P`, braided for the product braiding, that exhibits `P` as
the Deligne product of the linear categories `C` and `Z(A)`. -/
def IsProductWithCenter (k : Type w) [Field k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    (P : Type u₂) [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
    [BraidedCategory P] : Prop :=
  ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
    (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A),
    IsFusion k A ∧
      ∃ (_ : Preadditive (DrinfeldCenter A)) (_ : Linear k (DrinfeldCenter A)),
        DrinfeldCenter.IsInherited k A ∧
          ∃ (T : C × DrinfeldCenter A ⥤ P) (_ : T.Monoidal),
            IsDeligneProduct k T ∧ IsProdBraided T

/-- Two braided fusion categories `C` and `D` over an algebraically closed field `k` are Witt
equivalent when there are fusion categories `A₁` and `A₂` over `k` such that the Deligne
products `C ⊠ Z(A₁)` and `D ⊠ Z(A₂)` with the Drinfeld centres of `A₁` and `A₂` are braided
equivalent: some Deligne product `P₁` of `C` and `Z(A₁)` and some Deligne product `P₂` of `D`
and `Z(A₂)`, each a `k`-linear monoidal category with bilinear tensor product and with the
braiding for which its product functor is braided, are braided equivalent.

Convention: stated for all braided `k`-linear monoidal categories over an algebraically closed field and false unless both are fusion categories; non-degeneracy of the braidings is not required; the fusion categories `A₁`, `A₂` have their objects in the universe above that of the morphisms.

See more: egno-tensor-categories p.279 -/
def IsWittEquivalent (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] : Prop :=
  IsFusion k C ∧ IsFusion k D ∧
    ∃ (P₁ : Type (max u₁ (v + 1))) (_ : Category.{v} P₁) (_ : Preadditive P₁) (_ : Linear k P₁)
      (_ : MonoidalCategory P₁) (_ : MonoidalPreadditive P₁) (_ : MonoidalLinear k P₁)
      (_ : BraidedCategory P₁)
      (P₂ : Type (max u₂ (v + 1))) (_ : Category.{v} P₂) (_ : Preadditive P₂) (_ : Linear k P₂)
      (_ : MonoidalCategory P₂) (_ : MonoidalPreadditive P₂) (_ : MonoidalLinear k P₂)
      (_ : BraidedCategory P₂),
      IsProductWithCenter k C P₁ ∧ IsProductWithCenter k D P₂ ∧ IsBraidedEquivalent k P₁ P₂

end TensorCat
