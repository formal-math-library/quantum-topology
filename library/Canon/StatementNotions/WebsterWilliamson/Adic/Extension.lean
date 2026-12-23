import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenUnits

/-!
# The two extensions from an open substack

The restriction `j^*` of `ℓ`-adic systems to an open substack has a right adjoint, the direct image
`j_*`, and a left adjoint, the extension by zero `j_!`. The direct image is left exact, and the
extension by zero is exact. Both give functors of complexes.

## Main definitions

* `WebsterWilliamson.Adic.directImage F E U`: the derived direct image `j_*`.
* `WebsterWilliamson.Adic.extensionByZero F E U`: the extension by zero `j_!` of complexes.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S)

/-- The derived direct image `j_*` for the inclusion `j` of an open substack: the right derived
functor of the right adjoint of the restriction `j^*` of `ℓ`-adic systems.

See more: bbd-faisceaux-pervers p.45
See more: bbd-faisceaux-pervers p.44
See more: webster-williamson-geometric-construction-colored p.14
Convention: the ringed topos is that of the projective systems of Weil sheaves on a quotient stack, with the projective system of the rings `O / ℓ ^ m`, where `O` is the ring of integers of an extension of the `ℓ`-adic numbers. -/
def directImage : DerivedCategory.Plus (ModuleSystem (openSubstack U) F E) ⥤
    DerivedCategory.Plus (ModuleSystem S F E) :=
  (restriction F E U).rightAdjoint.rightDerivedFunctorPlus

/-- The extension by zero `j_!` of complexes for the inclusion `j` of an open substack: the left
adjoint of the restriction `j^*` of `ℓ`-adic systems, which is exact, on complexes.

See more: bbd-faisceaux-pervers p.44
See more: bbd-faisceaux-pervers p.45
See more: webster-williamson-geometric-construction-colored p.14
Convention: the ringed topos is that of the projective systems of Weil sheaves on a quotient stack, with the projective system of the rings `O / ℓ ^ m`, where `O` is the ring of integers of an extension of the `ℓ`-adic numbers. -/
def extensionByZero : DerivedCategory.Plus (ModuleSystem (openSubstack U) F E) ⥤
    DerivedCategory.Plus (ModuleSystem S F E) :=
  (restriction F E U).leftAdjoint.mapDerivedPlus

end WebsterWilliamson.Adic
