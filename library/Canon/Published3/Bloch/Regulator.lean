/-
The regulator on the extended pre-Bloch group.
-/
import Canon.Lemmas.ExtendedBloch.RegulatorHom

/-!
# The regulator homomorphism

The extended Rogers dilogarithm of flattenings satisfies the lifted five-term relations, so it
defines a homomorphism on the extended pre-Bloch group.

## Main definition

* `Published3.regulatorHom`: the regulator, from the extended pre-Bloch group to `ℂ / 4π²ℤ`.
-/

noncomputable section

open scoped Real

namespace Published3

/-- The **regulator** of the extended pre-Bloch group of `ℂ`: the homomorphism to `ℂ / 4π²ℤ` that
takes the class of a flattening to its extended Rogers dilogarithm.

See more: gtz-complex-volume-sl p.14 -/
def regulatorHom : ExtendedBloch.PreBlochGroup →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) :=
  QuotientAddGroup.lift ExtendedBloch.fiveTermRelations
    (Finsupp.liftAddHom fun w => zmultiplesHom _ (ExtendedBloch.regulator w))
    ExtendedBloch.fiveTermRelations_le_ker_regulatorSum

end Published3

end
