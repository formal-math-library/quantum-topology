import Canon.FieldTheory.MaxCyclotomic
import Canon.TensorCat.Deligne
import Canon.TensorCat.GaussSum
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.Modular
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.ProdTwist
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Twists and Gauss sums of pre-modular categories

The statement `TensorCat.twist_gaussSum_properties` collects the basic properties of the
twists `θ_X` and of the Gauss sums `τ^±` of a pre-modular category over an algebraically
closed field of characteristic zero: multiplicativity of the Gauss sums in Deligne products,
finite order of the twists, cyclotomicity of the Gauss sums, and, for a modular category, the
relations of the two Gauss sums with the global dimension and with each other.
-/

universe w v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- Basic properties of twists and Gauss sums.  Let `C` be a pre-modular category with twist
`θ` over an algebraically closed field `k` of characteristic zero.

* Let `C'` be a second pre-modular category, with twist `θ'`, and let a monoidal functor
  `T` from `C × C'` to a braided category `E` with duals exhibit `E` as the Deligne product of
  `C` and `C'`, compatibly with the braidings, and let an automorphism `θE` of the identity
  functor of `E` be the product of the twists `θ` and `θ'` along `T`.  Then `E` with `θE` is
  pre-modular, so that its Gauss sums are the sums over its simple objects, and each of them is
  the product of the corresponding Gauss sums of `C` and `C'`.
* The twist of each simple object of `C` has finite order, and both Gauss sums of `C` lie in
  the maximal cyclotomic subfield of `k`.
* If `C` is modular, the global dimension of `C` is the product of the two Gauss sums, the
  Gauss sum `τ⁻` is the complex conjugate of `τ⁺`, and `τ⁺ / τ⁻` has finite order.

Catalogue: qt-prop-basic-properties-of-twists-and-gauss-sums
First proved or stated (we believe): Anderson, Moore (1988), Rationality in conformal field theory; Vafa (1988), Toward classification of conformal theories; Rehren (1990), Braid group statistics and their superselection rules. -/
theorem twist_gaussSum_properties
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C]
    {C' : Type u₂} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    [BraidedCategory C'] [RightRigidCategory C']
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E]
    (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 C' ≅ 𝟭 C') (θE : 𝟭 E ≅ 𝟭 E) (T : C × C' ⥤ E) [T.Monoidal]
    (hθ : IsPremodular k θ) :
    (IsPremodular k θ' → IsDeligneProduct k T → IsProdBraided T →
      IsProdTwist T θ θ' θE →
      IsPremodular k θE ∧
        gaussSum k θE 1 = gaussSum k θ 1 * gaussSum k θ' 1 ∧
        gaussSum k θE (-1) = gaussSum k θ (-1) * gaussSum k θ' (-1)) ∧
    ((∀ X : SimpleClass C, IsOfFinOrder (twistScalar k θ X.out)) ∧
      gaussSum k θ 1 ∈ maxCyclotomic k ∧ gaussSum k θ (-1) ∈ maxCyclotomic k) ∧
    (IsModular k θ →
      globalDim k C = gaussSum k θ 1 * gaussSum k θ (-1) ∧
      (∃ z : maxCyclotomic k,
        (z : k) = gaussSum k θ 1 ∧ (cyclotomicConj k z : k) = gaussSum k θ (-1)) ∧
      IsOfFinOrder (gaussSum k θ 1 / gaussSum k θ (-1))) :=
  sorry

end TensorCat
