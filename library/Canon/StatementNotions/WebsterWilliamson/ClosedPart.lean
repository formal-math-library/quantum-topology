import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedComplement
import Canon.StatementNotions.WebsterWilliamson.Extension

/-!
# Restrictions of complexes of Weil sheaves to a closed substack

An open substack has a closed complement. The sheaves on it are the sheaves on the whole stack with
zero restriction to the open substack. The inclusion `i_*` of these sheaves has a left adjoint `i^*`
and a right adjoint `i^!`.

## Main definitions

* `WebsterWilliamson.Weil.ClosedSystem F R U`: the Weil sheaves on the closed complement.
* `WebsterWilliamson.Weil.closedImage F R U`: the direct image `i_*`.
* `WebsterWilliamson.Weil.closedPart F R U`: the derived functors of `i^*` and `i^!`.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

/-- The Weil sheaves on the closed complement of an open substack: the sheaves on the whole stack
whose restriction to the open substack is zero. -/
abbrev ClosedSystem : Type 1 :=
  (restriction F U R).kernel.FullSubcategory

instance : HasDerivedCategory (ClosedSystem F R U) :=
  .standard _

/-- The direct image `i_*` of Weil sheaves on the closed complement. -/
abbrev closedImage : ClosedSystem F R U ⥤ WeilSystem S F R :=
  (restriction F U R).kernel.ι

/-- The direct image `i_*` has a right adjoint, the sections with support `i^!`. -/
theorem isLeftAdjoint_closedImage : (closedImage F R U).IsLeftAdjoint :=
  inferInstance

/-- The direct image `i_*` has a left adjoint, the restriction `i^*`. -/
theorem isRightAdjoint_closedImage : (closedImage F R U).IsRightAdjoint :=
  inferInstance

/-- The restrictions of a complex to the closed complement of an open substack. Let `i` be the
inclusion of the complement. On sheaves, the restriction `i^*` is the left adjoint of the direct
image `i_*`, and the sections with support `i^!` are its right adjoint. This is the derived functor
of `i^!` for `true`, and of `i^*` for `false`.

See more: webster-williamson-geometric-construction-colored p.10
See more: bbd-faisceaux-pervers p.44
See more: bbd-faisceaux-pervers p.45
Convention: the closed complement is given by its sheaves: they are the sheaves on the whole stack with zero restriction to the open substack. -/
def closedPart : Bool → DerivedCategory.Plus (WeilSystem S F R) ⥤
    DerivedCategory.Plus (ClosedSystem F R U)
  | true =>
    have : (closedImage F R U).IsLeftAdjoint := isLeftAdjoint_closedImage F R U
    (closedImage F R U).rightAdjoint.rightDerivedFunctorPlus
  | false =>
    have : (closedImage F R U).IsRightAdjoint := isRightAdjoint_closedImage F R U
    (closedImage F R U).leftAdjoint.rightDerivedFunctorPlus

end WebsterWilliamson.Weil
