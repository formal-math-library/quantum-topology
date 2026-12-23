/-
The transition matrix of the random walk on a link diagram.
-/
import Canon.Topology.Knot.Virtual.Link

/-!
# The random walk on a link diagram

A walker follows the strands of an oriented link diagram.  On the upper strand of a crossing he
goes on; on the lower strand he goes on or jumps up to the upper one.  For a closed braid this walk
gives the Burau matrix, and for a knot its transition matrix gives the Alexander polynomial.

## Main definition

* `Published3.GaussDiagram.walkMatrix`: its transition matrix.
-/

namespace Published3.GaussDiagram

variable {R : Type*} [CommRing R]

/-- The **transition matrix of the random walk on a link diagram** with Gauss diagram `A`, with
weights in a commutative ring.  Its rows and columns are the passages of the link through the
crossings: the tail `(a, false)` of an arrow is the passage on the upper strand and the head
`(a, true)` the passage on the lower strand.  From the upper strand the walker goes on to the next
passage of the link, with weight `1`.  From the lower strand of a crossing of sign `ε` he goes on to
the next passage with weight `t ^ (-ε)`, and with weight `1 - t ^ (-ε)` he jumps up and goes on to
the passage that comes next on the upper strand.  Where both ways lead to one passage the weights
add up.

See more: standard notion (Lin and Wang, Random walk on knot diagrams, colored Jones polynomial and Ihara–Selberg zeta function)
See more: rozansky-universal-r-matrix p.18
Convention: for all link diagrams, with one matrix for all crossings, where the second source multiplies those of a braid; the walker jumps from the lower strand to the upper one, and stays below with weight `t⁻¹` at a positive and `t` at a negative crossing; a row is left, a column is reached. -/
def walkMatrix (A : LinkGaussDiagram) (t : Rˣ) : Matrix (Fin A.m × Bool) (Fin A.m × Bool) R :=
  fun p q =>
    if p.2 then
      (if A.next p = q then ((t ^ (-(A.sign p.1 : ℤ)) : Rˣ) : R) else 0) +
        if A.next (p.1, false) = q then 1 - ((t ^ (-(A.sign p.1 : ℤ)) : Rˣ) : R) else 0
    else if A.next p = q then 1 else 0

end Published3.GaussDiagram
