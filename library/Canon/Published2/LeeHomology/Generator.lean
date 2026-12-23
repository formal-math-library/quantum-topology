/-
Lee's generators: the chains of Lee's complex that belong to resolutions labelled by `a` and `b`.
-/
import Canon.Khovanov.Lee

/-!
# Lee's generators

Lee's complex of a link diagram is spanned by the resolutions of the diagram with a label `v₊` or
`v₋` on every circle.  In the basis `a = v₋ + v₊`, `b = v₋ - v₊` of the space of labels the
multiplication and the comultiplication of Lee become simple, and the resolutions with labels `a`
and `b`, each a tensor product of these vectors, span the complex as well.  When the two circles at
each crossing have different labels, such a chain is a cycle; these cycles are Lee's canonical
generators.

## Main definition

* `Published2.LeeHomology.generator x`: the chain of the resolution `x` with labels `a` and `b`.
-/

namespace Published2.LeeHomology

open Diagram KhovanovB

/-- The chain of Lee's complex that belongs to the **resolution `x` with labels `a` and `b`** on its
circles: the tensor product over the circles of the vector `a = v₋ + v₊` or `b = v₋ - v₊`, written
out as a combination of the resolutions with labels `v₊` and `v₋`.

See more: rasmussen-slice-genus p.4
See more: rasmussen-slice-genus p.5
Convention: the label `false` of a circle of `x` stands for `a` and `true` for `b`; among the basis vectors `false` is `v₊` and `true` is `v₋`, as in `KhovanovB.EnhancedState`. -/
def generator {D : PD} (x : EnhancedState D) : EnhancedState D → ℚ :=
  ∑ l : D.Circle x.state → Bool,
    (∏ C, if x.label C = true ∧ l C = false then (-1 : ℚ) else 1) •
      Pi.single (⟨x.state, l⟩ : EnhancedState D) 1

end Published2.LeeHomology
