import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenUnits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedExact

/-!
# Restrictions to a closed substack

An open substack has a closed complement. The sheaves on it are the sheaves on the whole stack with
zero restriction to the open substack. The inclusion `i_*` of these sheaves has a left adjoint, the
restriction `i^*`, and a right adjoint `i^!`, the sections with support in the complement.

## Main definitions

* `WebsterWilliamson.Adic.ClosedSystem F E U`: the `ℓ`-adic systems on the closed complement.
* `WebsterWilliamson.Adic.closedImage F E U`: the direct image `i_*` of these systems.
* `WebsterWilliamson.Adic.closedRestriction F E U`: the restriction `i^*` of complexes.
* `WebsterWilliamson.Adic.closedSupport F E U`: the derived sections with support `i^!`.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S)

/-- The `ℓ`-adic systems on the closed complement of an open substack: the systems on the whole
stack whose restriction to the open substack is zero. -/
abbrev ClosedSystem : Type 1 :=
  (restriction F E U).kernel.FullSubcategory

instance : HasDerivedCategory (ClosedSystem F E U) :=
  .standard _

/-- The direct image `i_*` of the systems on the closed complement. -/
abbrev closedImage : ClosedSystem F E U ⥤ ModuleSystem S F E :=
  (restriction F E U).kernel.ι

/-- The restriction `i^*` of complexes to the closed complement of an open substack: the left
adjoint of the direct image `i_*` of `ℓ`-adic systems, which is exact, on complexes.

See more: bbd-faisceaux-pervers p.44
See more: bbd-faisceaux-pervers p.45
See more: webster-williamson-geometric-construction-colored p.14
Convention: the closed complement is given by its sheaves, those on the whole stack with zero restriction to the open substack. The ringed topos is that of the projective systems of Weil sheaves on a quotient stack, with the rings `O / ℓ ^ m`. -/
def closedRestriction : DerivedCategory.Plus (ModuleSystem S F E) ⥤
    DerivedCategory.Plus (ClosedSystem F E U) :=
  (closedImage F E U).leftAdjoint.mapDerivedPlus

/-- The sections `i^!` of complexes with support in the closed complement of an open substack: the
right derived functor of the right adjoint of the direct image `i_*` of `ℓ`-adic systems.

See more: bbd-faisceaux-pervers p.45
See more: bbd-faisceaux-pervers p.44
See more: webster-williamson-geometric-construction-colored p.14
Convention: the closed complement is given by its sheaves, those on the whole stack with zero restriction to the open substack. The ringed topos is that of the projective systems of Weil sheaves on a quotient stack, with the rings `O / ℓ ^ m`. -/
def closedSupport : DerivedCategory.Plus (ModuleSystem S F E) ⥤
    DerivedCategory.Plus (ClosedSystem F E U) :=
  (closedImage F E U).rightAdjoint.rightDerivedFunctorPlus

end WebsterWilliamson.Adic
