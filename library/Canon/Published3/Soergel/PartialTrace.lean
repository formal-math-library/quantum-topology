import Canon.Lemmas.Soergel.PartialTrace

/-!
# The partial trace of complexes of graded bimodules

Closing the last strand of a braid corresponds to taking Hochschild cohomology with respect to the
last variable only: a complex of bimodules over the polynomial ring in `n + 1` variables gives one
over the polynomial ring in the first `n` variables for each of the Hochschild degrees zero and one.

## Main definitions

* `Published3.Soergel.partialTrace M j`: the partial trace of `M` in Hochschild degree `j`.
-/

noncomputable section

open Soergel

namespace Published3.Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- The **partial trace** of a complex `M` of graded bimodules over the polynomial ring in `n + 1`
variables, in the Hochschild degree `j`, which is `0` or `1`: the partial Hochschild cohomology with
respect to the last variable `y`.  It is the cohomology of the map `m ↦ y m - m y`, taken in each
term of `M`.  In degree `0` it consists of the elements of `M` that commute with `y`, in degree `1`
it is the quotient of `M` by the elements `y m - m y`.  Both are complexes of graded bimodules over
the polynomial ring in the first `n` variables, with the actions and the differential of `M`.  In
degree `1` the class of `m` has the internal degree of `m` minus `2`.

See more: elias-hogancamp-torus-link-homology p.27
See more: elias-hogancamp-torus-link-homology p.25
Convention: in the source the partial trace is a functor between derived categories; these are its two cohomology bimodules, for each term of `M`. -/
def partialTrace (M : BimoduleComplex k (n + 1)) : Fin 2 → BimoduleComplex k n
  | 0 => M.kerLast
  | 1 => .shift (-2) 0 M.quotLast

end Published3.Soergel

end
