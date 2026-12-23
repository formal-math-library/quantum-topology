/-
The summands of the Lee complex by the quantum grading modulo four.
-/
import Canon.Khovanov.BigradedCohomology

/-!
# The Lee complex modulo four

Lee's differential on the chains of an oriented link diagram is the sum of the Khovanov
differential, which keeps the quantum grading, and of a map that raises it by four.  So the chains
whose quantum gradings lie in one residue class modulo four form a subcomplex, and the Lee complex
is the direct sum of these subcomplexes.  Only two of them are not zero, as the quantum gradings of
a link with `n` components have the parity of `n`.

## Main definitions

* `Published3.Khovanov.leeSummand R D o r`: the summand of the quantum gradings congruent to `r`.
* `Published3.Khovanov.leeSummandStep R D o i q`: the step `q` of the quantum filtration of the
  summand that contains the quantum grading `q`, in homological degree `i`.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

variable (R : Type*) [CommRing R] (D : PD) (o : D.Orientation)

/-- **The summand of the Lee complex** `CKh′` of the oriented diagram `(D, o)` in the residue class
of `r` modulo `4`: the span of the generators whose quantum grading is congruent to `r`.  Lee's
differential maps it to itself.  For a link with `n` components the Lee complex is the direct sum of
the summands of `n` and of `n + 2`.

See more: rasmussen-slice-genus p.7
Convention: the source has rational coefficients, for which the library defines Lee's differential; the underlying group makes sense over any commutative ring. -/
def leeSummand (r : ℤ) : Submodule R (EnhancedState D → R) :=
  Submodule.span R {v | ∃ j : ℤ, j ≡ r [ZMOD 4] ∧ v ∈ quantumGrading R D o j}

/-- The step `q` of the quantum filtration of a summand of the Lee complex `CKh′` of the oriented
diagram `(D, o)`, in homological degree `i`: the span of the generators of homological degree `i`
whose quantum grading is at least `q` and is congruent to `q` modulo `4`.  With `q` running through
a residue class modulo `4`, these are the steps of the filtration that the quantum filtration of the
Lee complex gives to the summand of this class.

See more: rasmussen-slice-genus p.7
See more: rasmussen-slice-genus p.6
Convention: the filtration is decreasing; the coefficients are those of `leeSummand`. -/
def leeSummandStep (i q : ℤ) : Submodule R (EnhancedState D → R) :=
  Submodule.span R {v | ∃ j : ℤ, j ≡ q [ZMOD 4] ∧ q ≤ j ∧ v ∈ bigradedCochains R D o i j}

end Published3.Khovanov
