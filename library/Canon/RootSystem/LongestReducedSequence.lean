/-
Longest reduced sequences of a Cartan datum.
-/
import Canon.RootSystem.Basic
import Canon.RootSystem.ReducedWord
import Mathlib.Data.Set.Card

/-!
# Longest reduced sequences

Let `C` be the Cartan datum of a semisimple Lie algebra, with simple reflections `s_i` and `t`
positive roots.  A sequence of indices is a longest reduced sequence when it is reduced and has
`t` terms.  These are the reduced sequences of the longest element of the Weyl group; the link
with `QuantumGroup.CartanDatum.IsLongestWord`, which asks instead that no reduced sequence be
longer, is proved in the tests.

## Main definitions

* `QuantumGroup.CartanDatum.IsLongestReducedSequence`: reduced, with as many terms as there are
  positive roots.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- A longest reduced sequence for the semisimple Lie algebra with Cartan datum `C`: a finite
sequence `i = (i_1, …, i_k)` of indices of simple roots that is reduced, which means that no
sequence with fewer terms spells the element `w(i) = s_{i_1} ⋯ s_{i_k}` of the Weyl group, and
whose number of terms `k` is the number `t = |Φ₊|` of positive roots.

See more: habiro-le-unified-simple-lie p.41
Convention: stated for every Cartan datum on a finite index set, those of finite type being the data of the semisimple Lie algebras; a datum that is not of finite type has infinitely many positive roots and no longest reduced sequence. -/
def IsLongestReducedSequence (i : List I) : Prop :=
  C.IsReducedWord i ∧ (i.length : ℕ∞) = C.positiveRoots.encard

end CartanDatum

end QuantumGroup
