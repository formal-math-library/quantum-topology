/-
The value of a trivial arc in the stated skein module.
-/
import Canon.Lemmas.Skein.Cut.CapPictures

/-!
# The value of a trivial arc in the stated skein module

A trivial arc at the boundary of a stated tangle can be removed: in the stated skein module this
costs a scalar, which depends on the states of the two ends of the arc alone.  The defining
relations give the scalar for three pairs of states, and imply it for the fourth.  The four
scalars are the entries of the matrix `C` of the theory of stated skein algebras.

## Main definitions

* `Published2.StatedSkein.trivialArcValue r μ ν`: the value of a trivial arc whose higher end has
  the state `μ` and whose lower end has the state `ν`.
-/

namespace Published2.StatedSkein

/-- The *value of a trivial arc* at the boundary of a stated tangle, which has the state `μ` on its
higher end and the state `ν` on its lower end: the scalar by which the arc multiplies the class of
the tangle in the stated skein module.  It is `q^(-1/2)` for the states `μ = +`, `ν = -`, it is
`-q^(-5/2)` for `μ = -`, `ν = +`, and it is `0` if the two states are equal.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
See more: standard textbooks
Convention: r is the source's q^(1/2); the states + and - are the units 1 and -1 of ℤ; μ is the upper and ν the lower index of the source's C. -/
def trivialArcValue {R : Type*} [CommRing R] (r : Rˣ) (μ ν : ℤˣ) : R :=
  Skein.arcCoeff r μ ν

end Published2.StatedSkein
