/-
Central structures on a tensor category over a pair of braided tensor categories.
-/
import Canon.PrTensor.Central

/-!
# Central structures

For braided tensor categories `A` and `B`, Brochier, Jordan and Snyder call a tensor category
with an `A ⊠ Bᵇᵒᵖ`-central structure an `A`–`B`-algebra, and the structure an `A`–`B`-central
structure. `PrTensor.CentralAlg A B` is the tensor category together with the structure; this
file has the structure on a given tensor category.

* `PrTensor.CentralStructure A B C`: an `A`–`B`-central structure on the tensor category `C`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k]

/-- An `A`–`B`-central structure on a tensor category `C`, for braided tensor categories `A`
and `B` in the presentable setting: an `A ⊠ Bᵇᵒᵖ`-central structure, that is a braided
tensor functor to the Drinfeld centre of `C` from the Deligne–Kelly product of `A` and of `B`
with its braiding reversed. It is a functor `(a, b) ↦ F (a ⊠ b)` from `A × B` to the
Drinfeld centre of `C` that is cocontinuous and linear in each variable, monoidal for the
componentwise tensor product, and braided for the braiding of `A` and the reversed braiding
of `B`. With it `C` is an `A`–`B`-algebra. The field `k` is arbitrary.

The Drinfeld centre of the source has half-braidings `x ⊗ z ≅ z ⊗ x`, and it is this one with the
reversed braiding. So an `A`–`B`-central structure here is an `Aᵇᵒᵖ`–`Bᵇᵒᵖ`-central structure of
the source.

Convention: the braided tensor functor out of the Deligne–Kelly product `A ⊠ Bᵇᵒᵖ` is given by its restriction to pairs, a functor out of `A × B` cocontinuous and linear in each variable, the same datum by the universal property; half-braidings move the central object from the left to the right, in the source's Drinfeld centre from the right to the left, which reverses the braiding of the centre.

See more: brochier-jordan-snyder-dualizability p.35
See more: brochier-jordan-snyder-dualizability p.34
See more: brochier-jordan-snyder-dualizability p.35
See more: brochier-jordan-snyder-dualizability p.34 -/
structure CentralStructure (A B : BrTensCat k) (C : TensCat k) where
  /-- The central functor `(a, b) ↦ F (a ⊠ b)`. -/
  functor : A.carrier × B.bop.carrier ⥤ Center C.carrier
  /-- The central functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The central functor is braided, for the reversed braiding on the second factor. -/
  isProdBraided : TensorCat.IsProdBraided functor
  /-- The central functor is cocontinuous and linear in each variable. -/
  isCocontinuousBilinear :
    IsCocontinuousBilinear k (Functor.curry.obj (functor ⋙ Center.forget C.carrier))

namespace CentralStructure

variable {A B : BrTensCat k} {C : TensCat k}

instance instMonoidal (s : CentralStructure A B C) : s.functor.Monoidal :=
  s.monoidal

end CentralStructure

end PrTensor
