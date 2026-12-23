/-
The grading of the quantum matrix algebra O_q(M_n).
-/
import Canon.Published2.QuantumMatrix.Algebra
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The grading of the quantum matrix algebra

The defining relations of the quantum matrix algebra are homogeneous of degree two in the
generators, so that it is graded by the number of factors.

## Main definition

* `Published2.QuantumMatrix.degree R q n m`: the homogeneous component of degree `m`.
-/

universe u

namespace Published2.QuantumMatrix

/-- The homogeneous component of degree `m` of the quantum matrix algebra `O_q(M_n)`, graded with
all generators in degree one: the linear combinations of products of `m` generators.

Original citation: Brown, Goodearl, Lectures on Algebraic Quantum Groups.
See more: standard notion (Launois, Lenagan, Automorphisms of quantum matrices, arXiv:1112.2883,
Introduction) -/
def degree (R : Type u) [CommRing R] (q : Rˣ) (n m : ℕ) : Submodule R (OqM R q n) :=
  Submodule.span R (Set.range fun p : Fin m → Fin n × Fin n =>
    (List.ofFn fun a => FRTBialgebra.gen _ (p a).1 (p a).2).prod)

end Published2.QuantumMatrix
