/-
The members of `B(∞)` that survive in an integrable highest weight module.
-/
import Canon.Published3.Crystal.GlobalElement
import Canon.QuantumGroup.IntegrableModule

/-!
# The part of `B(∞)` that survives in `V(λ)`

Let `v_λ` be the highest weight vector of the integrable module `V(λ)` of a quantum group, and let
`G(b)`, for `b` in `B(∞)`, be the elements of the global crystal basis of the negative part.  The
vectors `G(b) v_λ` that are not zero form a basis of `V(λ)`.

## Main definition

* `Published3.BasisCrystal.surviving`: the set of the `b` in `B(∞)` with `G(b) v_λ ≠ 0`.
-/

namespace Published3.BasisCrystal

open QuantumGroup

/-- The part of the crystal `B(∞)` that survives in the integrable module `V(λ)` of dominant highest
weight `λ`: the set of the `b` for which the element `G(b)` of the global crystal basis does not
kill the highest weight vector of `V(λ)`.

See more: khovanov-lauda-i p.2
See more: standard textbooks -/
def surviving {I P : Type*} [AddCommGroup P] {C : CartanDatum I} (W : WeightLattice C P) (lam : P)
    (hlam : W.IsDominant lam) : Set (LusztigAlgebraB.crystal C) :=
  {b | globalElement b • IntegrableModule.vector W lam hlam ≠ 0}

end Published3.BasisCrystal
