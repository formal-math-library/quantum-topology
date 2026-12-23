/-
The parts of a Khovanov–Lauda–Rouquier algebra with given sequences at the bottom and the top.
-/
import Canon.KLR.Algebra
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# The diagrams between two sequences

The ring `R(ν)` is the direct sum of its parts `1_j R(ν) 1_i`, which consist of the combinations of
diagrams with the sequence `i` at the bottom and the sequence `j` at the top.  Composition of
diagrams makes the sequences the objects of a graded category with these parts as spaces of maps.

## Main definition

* `Published3.KLR.sequencePart c Q j i d`: the part of degree `d` of `1_j R(ν) 1_i`.
-/

namespace Published3.KLR

open KLRAlgebra

universe u v

variable {I : Type u} {k : Type v} [CommRing k]

/-- The part of degree `d` of the submodule `1_j R(ν) 1_i` of the Khovanov–Lauda–Rouquier algebra
`R(ν)`: the combinations of diagrams of degree `d` whose strands read `i` at the bottom and `j` at
the top.

See more: khovanov-lauda-i p.8
Convention: the product `a b` of two diagrams is `a` on top of `b`, so `1_i` stands on the right; the degrees are those of `KLRAlgebra.grading` for the form `c`, and the ring of coefficients and the matrix `Q` are arbitrary. -/
noncomputable def sequencePart (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    {ν : Multiset I} (j i : Seq ν) (d : ℤ) : Submodule k (KLRAlgebra Q ν) :=
  (grading c Q ν d).map (LinearMap.mulLeftRight k (idem Q j, idem Q i))

end Published3.KLR
