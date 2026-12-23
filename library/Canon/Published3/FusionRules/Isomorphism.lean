import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Equiv.Defs

/-!
# Isomorphisms of fusion rules

Fusion rules on a type `L` of labels are a family `N : L → L → L → ℕ` of multiplicities, in which
`N i j l` is the number of times the label `l` occurs in the product of the labels `i` and `j`.

* `Published3.FusionRuleIso N N'`: the isomorphisms from the fusion rules `N` to the fusion rules
  `N'`, that is, the bijections of the labels that preserve the multiplicities.
-/

namespace Published3

/-- An **isomorphism of fusion rules** from `N`, with labels in `L`, to `N'`, with labels in `L'`:
a bijection `e` from `L` to `L'` that preserves the multiplicities, so that `e l` occurs in the
product of `e i` and `e j` exactly as often as `l` occurs in the product of `i` and `j`. When `N`
and `N'` are the structure constants of two based rings, these are the isomorphisms of the based
rings, each given by its values on the basis.

See more: rowell-wang-math-tqc p.13
See more: egno-tensor-categories p.95 -/
structure FusionRuleIso {L L' : Type*} (N : L → L → L → ℕ) (N' : L' → L' → L' → ℕ)
    extends L ≃ L' where
  /-- The bijection preserves the multiplicities. -/
  map_coeff (i j l : L) : N' (toEquiv i) (toEquiv j) (toEquiv l) = N i j l

end Published3
