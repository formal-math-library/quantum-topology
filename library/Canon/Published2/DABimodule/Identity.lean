/-
The identity type DA bimodule of the algebra of a slice.
-/
import Canon.BorderedKnot.Bimodule

/-!
# The identity bimodule

The algebra of a slice has an identity bimodule. Its generators are the idempotents of the algebra,
and its only operation takes one element of the algebra and puts it out again.

## Main definitions

* `Published2.DABimodule.identityBimodule m k S`: the identity bimodule.
-/

namespace Published2.DABimodule

open BorderedKnot

/-- The identity bimodule of the algebra `B(m, k, S)` of a slice: the bimodule which underlies it is
the ring of idempotents, with one generator for each state, and the only operation is `δ¹₂(a) = a`.

See more: ozsvath-szabo-kauffman-states-bordered p.16 -/
noncomputable def identityBimodule (m k : ℕ) (S : Finset ℕ) : DAOperations m k S m k S where
  Gen := IdemState m k
  fintype := inferInstance
  left s := s
  right s := s
  maslov _ := 0
  alexander _ := 0
  op
    | s, [a], s' => if a.left = s ∧ a.right = s' then SliceAlgebra.basisElem a else 0
    | _, _, _ => 0

end Published2.DABimodule
