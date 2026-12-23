/-
Cartan data of finite-dimensional semisimple Lie algebras.
-/
import Canon.RootSystem.Basic
import Canon.RootSystem.Datum

/-!
# Cartan data of semisimple Lie algebras

A finite-dimensional semisimple complex Lie algebra enters the theory of quantum groups through
its Cartan matrix `a` and the symmetrizers `d` of it: the Cartan matrix is of finite type, and
on every simple factor the symmetrizers are the smallest ones, so that the invariant form
`(α_i, α_j) = d i * a i j` gives the short roots of the factor the square length `2`.

## Main definitions

* `CartanDatum.IsSemisimple`: the Cartan datum is that of a finite-dimensional semisimple Lie
  algebra.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The Cartan datum `C` is that of a finite-dimensional semisimple complex Lie algebra: `C` is
of finite type, and every connected component of its Dynkin diagram has an index with
symmetrizer `1`, so that the invariant form `(α_i, α_j) = d i * a i j` gives the short roots of
every simple factor of the Lie algebra the square length `2`.  The simple Lie algebras are the
case of an indecomposable datum.

See more: standard textbooks
Convention: the Lie algebra enters through its Cartan matrix and symmetrizers, the data from which the quantized enveloping algebra is built; the symmetrizers are the smallest ones on every simple factor, the normalisation of the invariant form that the sources use for a simple Lie algebra. -/
def IsSemisimple : Prop :=
  C.IsFiniteType ∧ C.IsNormalized

end CartanDatum

end QuantumGroup
