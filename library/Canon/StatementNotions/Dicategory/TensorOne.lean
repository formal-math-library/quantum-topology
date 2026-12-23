/-
Tensor products of 1-morphisms of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.SymmetricMonoidal
import Canon.StatementNotions.Dicategory.MoveEnds

/-!
# Tensor products of 1-morphisms

In a dicategory object in symmetric monoidal categories, source and target preserve tensor products
of 1-cells up to isomorphism. With its ends moved along these isomorphisms, the tensor product of
two 1-morphisms goes from the tensor product of their sources to that of their targets.

## Main definitions

* `StatementNotions.HomBicategory.tensorOne`: the tensor product of two 1-morphisms.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HomBicategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}} {a a' b b' : C.C₀.carrier}

/-- The tensor product of two 1-morphisms: that of the 1-cells, with source and target moved along
the comparisons of tensor products of the source and the target functor.

See more: bdh-conformal-nets-iv p.5 -/
def tensorOne (D : HomBicategory C a a') (E : HomBicategory C b b') :
    HomBicategory C (a ⊗ b) (a' ⊗ b') :=
  moveEnds (D.1 ⊗ E.1)
    ((Smc.tensorator C.s₀ D.1 E.1).symm ≪≫ (eqToIso D.2.1 ⊗ᵢ eqToIso E.2.1))
    ((Smc.tensorator C.t₀ D.1 E.1).symm ≪≫ (eqToIso D.2.2 ⊗ᵢ eqToIso E.2.2))

end StatementNotions.HomBicategory
