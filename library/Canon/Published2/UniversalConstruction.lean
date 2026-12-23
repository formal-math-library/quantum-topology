/-
The universal construction of a state space from a pairing.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The universal construction

An invariant of closed manifolds, or of closed foams, attaches a module to a boundary: the free
module on the objects with this boundary, its states, divided by the combinations that the
invariant sends to zero after every gluing with an object of the opposite boundary, a test.  The
construction only needs the matrix of the values of the invariant on the glued objects.

## Main definitions

* `Published2.UniversalConstruction.Space z`: the module of the matrix `z` of values.
* `Published2.UniversalConstruction.vector z x`: the vector of the state `x`.
* `Published2.UniversalConstruction.evaluate z y`: the linear form of the test `y`.
-/

noncomputable section

namespace Published2.UniversalConstruction

variable {X Y k : Type*} [CommRing k] (z : X → Y → k)

/-- The combinations of states that the values send to zero for every test. -/
def kernel : Submodule k (X →₀ k) :=
  ⨅ y, LinearMap.ker (Finsupp.linearCombination k fun x => z x y)

/-- The state space of the **universal construction** for the values `z x y` of an invariant on the
gluings of the states `x` with the tests `y`: the free module on the states, divided by the
combinations `∑ v(x) x` with `∑ v(x) z x y = 0` for every test `y`.

See more: robert-wagner-closed-formula-evaluation p.40
See more: cmrss-reshetikhin-turaev-tqfts p.13
Convention: the two sets and the matrix of values are arbitrary; in the sources they are the cobordisms, or foams, with a given boundary, those with the opposite boundary, and the invariant of the glued closed object. -/
def Space : Type _ :=
  (X →₀ k) ⧸ kernel z
deriving AddCommGroup, Module k

/-- The **vector** of the state `x` in the state space of the universal construction: the class of
the combination with the single state `x` and the coefficient `1`.

See more: cmrss-reshetikhin-turaev-tqfts p.13 -/
def vector (x : X) : Space z :=
  Submodule.Quotient.mk (Finsupp.single x 1)

/-- The **linear form of the test** `y` on the state space of the universal construction: it sends
the vector of every state `x` to the value `z x y`.

See more: robert-wagner-closed-formula-evaluation p.40 -/
def evaluate (y : Y) : Space z →ₗ[k] k :=
  (kernel z).liftQ (Finsupp.linearCombination k fun x => z x y) (iInf_le _ y)

end Published2.UniversalConstruction

end
