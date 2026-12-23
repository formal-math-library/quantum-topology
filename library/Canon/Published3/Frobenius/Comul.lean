import Canon.RingTheory.Frobenius.Separable

/-!
# The comultiplication of a Frobenius algebra

* `Published3.Frobenius.comul F`: the comultiplication `a ↦ ∑ (a xᵢ) ⊗ yᵢ` of an algebra with a
  Frobenius structure `F` whose Frobenius element is `∑ xᵢ ⊗ yᵢ`.
-/

open scoped TensorProduct

namespace Published3.Frobenius

/-- The **comultiplication** of a Frobenius algebra `A` over a commutative ring `k`: if
`e = ∑ xᵢ ⊗ yᵢ` is the Frobenius element, it is the linear map `a ↦ (a ⊗ 1) e`, that is
`a ↦ ∑ (a xᵢ) ⊗ yᵢ`.

See more: carqueville-runkel-introductory-lectures-tqft p.30
See more: kock-frobenius-algebras-2d-tqft-notes p.26
See more: standard textbooks -/
def comul {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (F : Algebra.FrobeniusStructure k A) :
    A →ₗ[k] A ⊗[k] A :=
  LinearMap.mulRight k F.copairing ∘ₗ
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap

end Published3.Frobenius
