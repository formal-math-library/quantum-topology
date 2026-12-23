/-
The S-matrix of the Kauffman bracket.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The S-matrix of the Kauffman bracket

The topological field theories of the Kauffman bracket have an S-matrix, whose entries are the
values of the coloured Hopf links.  The even colours are those of the `SO(3)` theory at an odd
level.  The same formula at all colours is the S-matrix of the quantum group of `sl(2)`; the
Kauffman bracket has the opposite sign there when one of the two colours is odd and the other even.

## Main definitions

* `Published2.KauffmanSMatrix.entry q i j`: the entry of the S-matrix.
-/

namespace Published2.KauffmanSMatrix

/-- The **entry `[(i + 1) (j + 1)]` of the S-matrix** at the colours `i` and `j`, a quantum integer
in the value `q = A²` of the variable: it is `1` at the colours `0` and `0`.

See more: larsen-wang-density-so-3 p.4
See more: larsen-wang-density-so-3 p.10
Convention: the source's `A²` is any unit `q` of any commutative ring, and the colours need not be even as in the source, where for odd `i + j` the Hopf link has the opposite sign in the Kauffman bracket. -/
def entry {R : Type*} [CommRing R] (q : Rˣ) (i j : ℕ) : R :=
  balancedInt q (((i + 1) * (j + 1) : ℕ) : ℤ)

end Published2.KauffmanSMatrix
