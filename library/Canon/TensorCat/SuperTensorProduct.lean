import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Condensable
import Canon.TensorCat.Deligne
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.SuperVec
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The tensor product of braided fusion categories over super vector spaces

Let `C₁` and `C₂` be braided fusion categories over an algebraically closed field `k` of
characteristic zero, each with a braided full embedding `e₁`, `e₂` of the category `sVec` of
super vector spaces into its Müger centre.  In the Deligne product `C₁ ⊠ C₂` the odd lines `f`
of the two copies of `sVec` give the object `X = e₁ f ⊠ e₂ f`, a transparent object with
`X ⊗ X ≅ 𝟙` whose braiding with itself is the identity, and `E = 𝟙 ⊕ X` is a commutative
algebra, the same for every choice of the isomorphism `X ⊗ X ≅ 𝟙`.  The tensor product
`C₁ ⊠_sVec C₂` over `sVec` is the braided category of `E`-modules in `C₁ ⊠ C₂`: it identifies
the two copies of `sVec`.

The product is given here as a property of a braided category `Z`: neither a Deligne product
nor a category of modules is constructed.

## Main definitions

* `TensorCat.SuperVec.fermionLine k`: the odd line of `sVec`.
* `TensorCat.IsSuperTensorProduct k e₁ e₂ Z`: the braided category `Z` is the tensor product
  over `sVec` of the braided fusion categories in which `sVec` is embedded by `e₁` and `e₂`.
-/

universe w v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits groupCohomology

/-- The odd line of the category `sVec` of super vector spaces over `k`: the super vector
space with one basis vector, of odd degree. -/
abbrev SuperVec.fermionLine (k : Type w) [Field k] : (SuperVec k).1 :=
  VecG.single k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (Multiplicative.ofAdd 1)

open MonObj in
/-- The braided `k`-linear monoidal category `Z` is the tensor product `C₁ ⊠_sVec C₂` over
super vector spaces of the braided fusion categories `C₁` and `C₂` over the algebraically
closed field `k` of characteristic 0, with `sVec` embedded by the full and faithful
`k`-linear braided functors `e₁` and `e₂`.  With `f` the odd line of `sVec`, it is asked that

* the images of `e₁` and `e₂` lie in the Müger centres: every object isomorphic to an
  `e₁ V` centralizes all of `C₁`, and likewise for `e₂`;
* there is a Deligne product `P` of `C₁` and `C₂`: a braided `k`-linear monoidal category
  with bilinear tensor product and a monoidal functor `T : C₁ × C₂ ⥤ P`, braided for the
  product braiding, exhibiting `P` as their Deligne product; `P` has coequalizers,
  preserved by tensoring on either side;
* there is a condensable algebra `E = 𝟙 ⊕ X` in `P`, for `X = T (e₁ f, e₂ f)`: a direct
  sum of `𝟙` and `X`, with unit the inclusion of `𝟙` and multiplication on `X ⊗ X` an
  isomorphism `X ⊗ X ≅ 𝟙` followed by the unit;
* `Z` is equivalent, by a `k`-linear braided monoidal functor, to the local `E`-modules in
  `P`, with the tensor product over `E` and the braiding induced by `P`.

Convention: the regular algebra for the maximal Tannakian subcategory in `sVec ⊠ sVec` is written out: `E = 𝟙 ⊕ (f ⊠ f)`, multiplied by any isomorphism `(f ⊠ f) ⊗ (f ⊠ f) ≅ 𝟙`, all choices giving isomorphic algebras as `k` is algebraically closed; `E` is transparent, so its modules are all local.

See more: jones-morrison-nikshych-rowell-g-crossed p.7
See more: jones-morrison-nikshych-rowell-g-crossed p.8
See more: jones-morrison-nikshych-rowell-g-crossed p.7
See more: jones-morrison-nikshych-rowell-g-crossed p.8 -/
def IsSuperTensorProduct (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C₁ : Type u₁} [Category.{v} C₁] [Preadditive C₁] [Linear k C₁] [MonoidalCategory C₁]
    [BraidedCategory C₁] [IsFusion k C₁]
    {C₂ : Type u₂} [Category.{v} C₂] [Preadditive C₂] [Linear k C₂] [MonoidalCategory C₂]
    [BraidedCategory C₂] [IsFusion k C₂]
    (e₁ : (SuperVec k).1 ⥤ C₁) [e₁.Braided] [e₁.Additive] [e₁.Linear k] [e₁.Full] [e₁.Faithful]
    (e₂ : (SuperVec k).1 ⥤ C₂) [e₂.Braided] [e₂.Additive] [e₂.Linear k] [e₂.Full] [e₂.Faithful]
    (Z : Type u₃) [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
    [BraidedCategory Z] : Prop :=
  e₁.essImage ≤ mugerCenter C₁ ∧ e₂.essImage ≤ mugerCenter C₂ ∧
  ∃ (P : Type (max u₁ u₂)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
    (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : MonoidalPreadditive P)
    (_ : MonoidalLinear k P) (_ : HasCoequalizers P)
    (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
    (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X))
    (T : C₁ × C₂ ⥤ P) (_ : T.Monoidal),
    IsDeligneProduct k T ∧ IsProdBraided T ∧
    ∃ (E : P) (_ : MonObj E) (_ : IsCommMonObj E),
      IsCondensable k E ∧
      (∃ (b : BinaryBicone (𝟙_ P)
          (T.obj (e₁.obj (SuperVec.fermionLine k), e₂.obj (SuperVec.fermionLine k))))
          (i : E ≅ b.pt),
        Nonempty b.IsBilimit ∧ η[E] ≫ i.hom = b.inl ∧
        ∃ φ : T.obj (e₁.obj (SuperVec.fermionLine k), e₂.obj (SuperVec.fermionLine k)) ⊗
            T.obj (e₁.obj (SuperVec.fermionLine k), e₂.obj (SuperVec.fermionLine k)) ≅ 𝟙_ P,
          ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E]) ∧
      ∃ (H : Z ⥤ LocalMod E) (_ : H.Braided), H.IsEquivalence ∧ H.Additive ∧ H.Linear k

end TensorCat
