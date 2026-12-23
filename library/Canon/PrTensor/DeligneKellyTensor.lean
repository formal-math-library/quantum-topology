/-
The Deligne–Kelly tensor product of two tensor categories, as a tensor category together
with its functor of pure tensors.
-/
import Canon.PrTensor.Cells

/-!
# The Deligne–Kelly tensor product of tensor categories as a datum

* `PrTensor.DeligneKellyTensorProduct C D`: a Deligne–Kelly tensor product `C ⊠ D` of two
  tensor categories in the presentable setting: a tensor category together with its functor
  of pure tensors `(c, d) ↦ c ⊠ d`, which is universal among the functors out of `C × D` that
  are cocontinuous and linear in each variable, and monoidal for the componentwise tensor
  product. These are the tensor categories with a presentation `PrTensor.TensCat.Product`.
-/

namespace PrTensor

open CategoryTheory

universe u

/-- A Deligne–Kelly tensor product of the tensor categories `C` and `D` in the presentable
setting, regarded as a tensor category: a tensor category `carrier`, written `C ⊠ D`, and a
functor `pureTensor`, written `(c, d) ↦ c ⊠ d`, from `C × D` to it, such that

* the functor is universal among the functors out of `C × D` that preserve small colimits and
  are linear in each variable: the category of `C ⊠ D` is the Deligne–Kelly product of the
  categories of `C` and `D`;
* the functor is monoidal for the componentwise tensor product of `C × D`, so that
  `(c₁ ⊠ d₁) ⊗ (c₂ ⊠ d₂) ≅ (c₁ ⊗ c₂) ⊠ (d₁ ⊗ d₂)` coherently.

The tensor product of `C ⊠ D`, being that of a tensor category, is cocontinuous in each
variable; it extends this rule on pure tensors, and two such structures are monoidally
equivalent, compatibly with the pure tensors.

Convention: the tensor structure is a datum, of which the rule on pure tensors is asked up to coherent isomorphism, as a monoidal structure on the functor `⊠`; it is then unique up to monoidal equivalence, and its existence, which the source asserts, is not part of the notion.

See more: brochier-jordan-snyder-dualizability p.37
See more: brochier-jordan-snyder-dualizability p.22
See more: brochier-jordan-snyder-dualizability p.37
See more: brochier-jordan-snyder-dualizability p.22 -/
structure DeligneKellyTensorProduct {k : Type u} [Field k] (C D : TensCat k) where
  /-- The tensor category `C ⊠ D`. -/
  carrier : TensCat k
  /-- The functor of pure tensors `(c, d) ↦ c ⊠ d`. -/
  pureTensor : C.carrier × D.carrier ⥤ carrier.carrier
  /-- The rule on pure tensors: the functor is monoidal for the componentwise tensor
  product. -/
  [monoidal : pureTensor.Monoidal]
  /-- The functor of pure tensors is a universal cocontinuous bilinear functor. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k (Functor.curry.obj pureTensor)

instance DeligneKellyTensorProduct.instMonoidal {k : Type u} [Field k] {C D : TensCat k}
    (P : DeligneKellyTensorProduct C D) : P.pureTensor.Monoidal :=
  P.monoidal

end PrTensor
