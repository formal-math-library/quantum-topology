import Canon.Braid.Perm
import Canon.Published.Hecke.QuantumInteger
import Canon.Published.Young.StandardTableau
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The seminormal operators on the standard tableaux of a shape

On the vector space with a basis indexed by the standard tableaux of a shape, a generator of the
Hecke algebra sends the vector of a tableau to a combination of this vector and of the vector of the
filling in which two consecutive numbers have changed places. The coefficients depend only on the
difference of the contents of the two cells.

## Main definitions

* `Published.Hecke.axialDistance t i`: the content of the cell numbered `i + 1` minus the content
  of the cell numbered `i`.
* `Published.Hecke.tableauVector K t`: the basis vector of a standard filling `t`, and `0` for a
  filling that is not standard.
* `Published.Hecke.seminormalOperator q i`: the action of the `i`-th generator.
-/

namespace Published.Hecke

open Published.Young Braid.BraidGroup

variable {K : Type*} [Field K] {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- The axial distance of a filling `t` at `i`: the content of the cell with the number `i + 1`
minus the content of the cell with the number `i`. -/
def axialDistance (t : D ≃ Fin m) (i : Fin (m - 1)) : ℤ :=
  content (t.symm ⟨i + 1, by omega⟩) - content (t.symm ⟨i, by omega⟩)

variable (K) in
/-- The vector of a filling `t` in the vector space on the standard tableaux of its shape: the
basis vector of `t` if `t` is standard, and `0` if it is not. -/
noncomputable def tableauVector (t : D ≃ Fin m) : StandardTableau D m →₀ K :=
  if h : IsStandard t then Finsupp.single ⟨t, h⟩ 1 else 0

/-- The action of the `i`-th generator of the Hecke algebra with quadratic relation
`(T - q) (T + 1) = 0` on the vector space on the standard tableaux of a shape: for the axial
distance `d` of a standard tableau `t` at `i`, the vector of `t` goes to `q ^ d / [d]_q` times
itself plus `[d + 1]_q / [d]_q` times the vector of the filling obtained from `t` by exchanging the
numbers `i` and `i + 1`. -/
noncomputable def seminormalOperator (q : K) (i : Fin (m - 1)) :
    Module.End K (StandardTableau D m →₀ K) :=
  Finsupp.linearCombination K fun t =>
    (q ^ axialDistance t.1 i / quantumInteger q (axialDistance t.1 i)) • tableauVector K t.1 +
      (quantumInteger q (axialDistance t.1 i + 1) / quantumInteger q (axialDistance t.1 i)) •
        tableauVector K (t.1.trans (adjSwap m i))

end Published.Hecke
