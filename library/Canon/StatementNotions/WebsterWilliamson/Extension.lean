import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenUnits
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Extensions of Weil sheaves from an open substack

The restriction `j^*` of Weil sheaves to an open substack has a right adjoint, the direct image
`j_*`, and a left adjoint, the extension by zero `j_!`.

## Main definitions

* `WebsterWilliamson.Weil.extension F R U`: the functors `j_*` and `j_!` on complexes.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

/-- The functors that the inclusion `j` of an open substack gives from the complexes on it to those
on the whole stack: the derived direct image `j_*` for `true`, and the extension by zero `j_!` for
`false`.

See more: bbd-faisceaux-pervers p.44
See more: bbd-faisceaux-pervers p.45
See more: webster-williamson-geometric-construction-colored p.10
Convention: the complexes are those of all projective systems of sheaves of `R`-modules with a Frobenius isomorphism. They are the modules on a ringed topos, as in 1.4.1, and the `ℓ`-adic sheaves are among them. -/
def extension : Bool → DerivedCategory.Plus (WeilSystem (openSubstack U) F R) ⥤
    DerivedCategory.Plus (WeilSystem S F R)
  | true => (restriction F U R).rightAdjoint.rightDerivedFunctorPlus
  | false => (restriction F U R).leftAdjoint.mapDerivedPlus

end WebsterWilliamson.Weil
