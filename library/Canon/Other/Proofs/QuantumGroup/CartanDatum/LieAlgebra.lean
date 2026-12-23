import Canon.Other.Proofs.QuantumGroup.CartanDatum
import Mathlib.Algebra.Lie.SerreConstruction

/-!
# The Lie algebra of a Cartan datum

A Cartan datum determines a Lie algebra over every commutative ring through Serre's presentation,
which Mathlib gives as `Matrix.ToLieAlgebra`. In finite type over a field of characteristic zero it
is the split semisimple Lie algebra with that Cartan matrix.

## Main definitions

* `Canon.CartanDatum.cartanMatrix`: the Cartan matrix of a Cartan datum.
* `Canon.CartanDatum.lieAlgebra`: the Lie algebra of a Cartan datum.
* `Canon.CartanDatum.lieH`, `Canon.CartanDatum.lieE`, `Canon.CartanDatum.lieF`: its generators.
-/

noncomputable section

namespace Canon.CartanDatum

open CartanMatrix

/-- The Cartan matrix of a Cartan datum: the entry at `(i, j)` is `a i j = ⟨h_i, α_j⟩`.


-/
abbrev cartanMatrix {I : Type*} (D : CartanDatum I) : Matrix I I ℤ := Matrix.of D.a

variable {I : Type*} [DecidableEq I] (D : CartanDatum I) (k : Type*) [CommRing k]

/-- The Lie algebra `g` of a Cartan datum over `k`, given by the generators `h i`, `e i`, `f i`
and Serre's relations for the matrix `a i j`. In finite type over a field of characteristic zero
it is the split semisimple Lie algebra with this Cartan matrix.



-/
abbrev lieAlgebra : Type _ := Matrix.ToLieAlgebra k D.cartanMatrix

/-- The Chevalley generator `h i` of the Lie algebra of a Cartan datum.

-/
abbrev lieH (i : I) : D.lieAlgebra k :=
  LieSubmodule.Quotient.mk (FreeLieAlgebra.of k (Generators.H i))

/-- The Chevalley generator `e i` of the Lie algebra of a Cartan datum.

-/
abbrev lieE (i : I) : D.lieAlgebra k :=
  LieSubmodule.Quotient.mk (FreeLieAlgebra.of k (Generators.E i))

/-- The Chevalley generator `f i` of the Lie algebra of a Cartan datum.

-/
abbrev lieF (i : I) : D.lieAlgebra k :=
  LieSubmodule.Quotient.mk (FreeLieAlgebra.of k (Generators.F i))

end Canon.CartanDatum

end
