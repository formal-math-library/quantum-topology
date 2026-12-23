/-
Pseudonatural equivalences with a chosen inverse.
-/
import Canon.Lemmas.StatementNotions.PseudonaturalEquivalence

/-!
# Pseudonatural equivalences with a chosen inverse

A pseudonatural transformation whose components are equivalences has an adjoint inverse. We choose
one.

## Main definitions

* `StatementNotions.equivalenceOfTrans θ h`: a pseudonatural equivalence `θ` with a chosen adjoint
  inverse.
-/

noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}

/-- The adjoint equivalence of pseudofunctors that a pseudonatural equivalence `θ` is part of: `θ`
with a chosen adjoint inverse and its adjunction data. The choice is unique up to a unique
isomorphism that is compatible with these data.

See more: schommer-pries-thesis-2d-extended-tqft p.116
See more: schommer-pries-thesis-2d-extended-tqft p.290
See more: schommer-pries-thesis-2d-extended-tqft p.291
Convention: the adjoint inverse and its adjunction data are chosen, as in the source; they exist as the components of `θ` are equivalences. -/
def equivalenceOfTrans (θ : F ⟶ G) (h : Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence θ) :
    F ≌ G where
  hom := θ
  inv := (exists_adjoint_inverse h).choose
  unit := (exists_adjoint_inverse h).choose_spec.choose
  counit := (exists_adjoint_inverse h).choose_spec.choose_spec.choose
  left_triangle := (exists_adjoint_inverse h).choose_spec.choose_spec.choose_spec

end StatementNotions
