import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon
import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical
import Canon.Other.Proofs.QuantumInvariant.RenormalizedInvariant

/-!
# The renormalised invariant of links coloured by typical modules

A closed graph coloured by weight modules of the unrolled quantum group of `sl₂`, with an edge
coloured by a typical module `V_α`, is cut at that edge; the cut graph evaluates to a scalar, and
the value of the closed graph is this scalar times the modified dimension of `α`.

## Main definitions

* `Canon.UnrolledWeightModule.isTypical`
* `Canon.UnrolledWeightModule.IsTypicalRenormalizedValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

variable (r : ℕ) [r.AtLeastTwo]

/-- The typical modules: the weight modules isomorphic to `V_α` for some parameter `α` in
`(ℂ ∖ ℤ) ∪ rℤ`.

-/
def isTypical : ObjectProperty (UnrolledWeightModule r) := fun V =>
  ∃ α ∈ typicalParameters r, Nonempty (V ≅ highestWeightModule r α)

/-- `x` is a value of the renormalised invariant `F'` of the closed coloured graph `L`: `L` has a
cutting presentation at a typical colour `V ≅ V_α` whose evaluation is `c` times the identity, and
`x` is `d(α) c`, with `d` the modified dimension.


-/
def IsTypicalRenormalizedValue (L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)) (x : ℂ) :
    Prop :=
  ∃ α ∈ typicalParameters r, ∃ V : UnrolledWeightModule r,
    Nonempty (V ≅ highestWeightModule r α) ∧
      ∃ (T : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
          [(V, true)] [(V, true)]) (c : ℂ),
        IsCuttingPresentation L T ∧ cutEndomorphism T = c • 𝟙 V ∧ x = modifiedDim r α * c

end Canon.UnrolledWeightModule
