import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.PresentedGroup

/-!
# The lamplighter group

## Main definitions

* `Published2.Lamplighter.relators`: the relators of the lamplighter group.
* `Published2.LamplighterGroup`: the lamplighter group.
-/

namespace Published2

open FreeGroup
open scoped commutatorElement

/-- The relators of the lamplighter group in the generators `a = of 0` and `t = of 1`: the square of
`a`, and the commutators of `a` with its conjugates `tⁿ a t⁻ⁿ` for `n ≥ 1`.

Original citation: Baumslag, Wreath products and finitely presented groups.
See more: Cleary, Riley, A finitely presented group with unbounded dead-end depth, arXiv:math/0406443,
Section 1 (after Baumslag, 1961); Druţu, Kapovich, Geometric Group Theory -/
def Lamplighter.relators : Set (FreeGroup (Fin 2)) :=
  let a : FreeGroup (Fin 2) := of 0
  let t : FreeGroup (Fin 2) := of 1
  {a ^ 2} ∪ {r | ∃ n : ℕ, 1 ≤ n ∧ r = ⁅a, t ^ n * a * (t ^ n)⁻¹⁆}

/-- The **lamplighter group**, the restricted wreath product of a group of order two with the
integers, by generators and relations.

Original citation: Baumslag, Wreath products and finitely presented groups.
See more: Cleary, Riley, A finitely presented group with unbounded dead-end depth, arXiv:math/0406443,
Section 1 (after Baumslag, 1961); Druţu, Kapovich, Geometric Group Theory -/
abbrev LamplighterGroup : Type :=
  PresentedGroup Lamplighter.relators

end Published2
