/-
The right action of a braided tensor category on a centered bimodule category.
-/
import Canon.PrTensor.HComposite

/-!
# The action of a braided tensor category on a centered bimodule category

For braided tensor categories `A` and `B`, the 2-morphisms of the Morita theory of braided tensor
categories are the centered bimodule categories `M` between `A`–`B`-central algebras `C` and `D`.
The central functor of `D` makes the right `D`-module category `M` a right `B`-module category.
Composing `M` with a centered bimodule category between `B`–`B'`-central algebras is taking the
relative tensor product over `B` for this action.

* `Published3.centeredRightAction M`: the right action of `B` on `M`.
-/

namespace Published3

open CategoryTheory MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-- The right action of the braided tensor category `B` on a centered bimodule category `M`
between the `A`–`B`-central algebras `C` and `D`: the right action of `D` on `M`, restricted along
the central functor `b ↦ F_D (𝟙 ⊠ b)` from `B` to `D`. So `b` acts by `m ↦ m ⊙ᵣ F_D (𝟙 ⊠ b)`, and
the associativity and unit isomorphisms are those of the action of `D` after the monoidal structure
of the central functor.

Convention: `B` acts through the target `D`; through the source `C` it acts from the left, and the centered structure of `M` identifies the two.

See more: brochier-jordan-snyder-dualizability p.35
See more: brochier-jordan-snyder-dualizability p.42 -/
@[instance_reducible]
noncomputable def centeredRightAction (M : CenteredBimod C D) :
    MonoidalRightAction B.carrier M.carrier :=
  M.rightAction

end Published3
