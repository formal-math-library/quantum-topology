/-
The regular central algebra of a braided tensor category: the identity 1-morphism of the
Morita theory of braided tensor categories.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.Central

/-!
# The regular central algebra

A braided tensor category `A` is a central algebra over the pair `A`, `A`: its braiding and
the reverse of its braiding give two functors from `A` to its Drinfeld centre, which
assemble into one braided tensor functor from `A ⊠ Aᵇᵒᵖ`. In the Morita theory of braided
tensor categories of Brochier, Jordan and Snyder this is the identity 1-morphism of `A`.

* `PrTensor.CentralAlg.regular.centralFunctor A`: the canonical functor from `A × A` to the
  Drinfeld centre of `A`.
* `PrTensor.CentralAlg.regular A`: the regular central algebra of `A`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k]

namespace CentralAlg

/-- The central functor of the regular central algebra of a braided tensor category `A`
with braiding `β`: the functor `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)` from `A × A` to the
Drinfeld centre of `A`, the tensor product in the centre of the image of `a` under the
canonical functor of the braiding and the image of `b` under the canonical functor of the
reversed braiding. -/
noncomputable def regular.centralFunctor (A : BrTensCat k) :
    A.carrier × A.bop.carrier ⥤ Center A.carrier :=
  (Center.ofBraided A.carrier).prod (Center.ofBraided A.bop.carrier) ⋙ tensor (Center A.carrier)

/-- The regular central algebra of a braided tensor category `A`, the identity 1-morphism
of `A`: the tensor category `A` itself with the canonical central functor
`(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)` from `A × A` to its Drinfeld centre, the tensor
product in the centre of the images of `a` and `b` under the canonical functors given by
the braiding `β` of `A` and by its reverse.

Convention: in Mathlib's Drinfeld centre the central object stands on the left of its half-braiding, so the two canonical functors are `a ↦ (a, β_{a,-})` and `b ↦ (b, β_{-,b}⁻¹)`, the second being Mathlib's canonical functor of the braiding reverse.

See more: brochier-jordan-snyder-dualizability p.35
See more: brochier-jordan-snyder-dualizability p.29 -/
noncomputable def regular (A : BrTensCat k) : CentralAlg A A where
  toTensCat := A.toTensCat
  functor := regular.centralFunctor A
  monoidal := PrTensorLemmas.regularFunctorMonoidal A.carrier
  isProdBraided := PrTensorLemmas.isProdBraided_regularFunctor A.carrier
  isCocontinuousBilinear :=
    PrTensorLemmas.isCocontinuousBilinear_regularFunctor k A.carrier A.isPrTensor

end CentralAlg

end PrTensor
