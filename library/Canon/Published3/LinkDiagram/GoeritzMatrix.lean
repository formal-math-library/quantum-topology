/-
The Goeritz matrix of a checkerboard coloured link diagram.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Published3.LinkDiagram.TaitGraph

/-!
# The Goeritz matrix of a link diagram

A checkerboard colouring of a link diagram gives a symmetric integer matrix with one row and one
column for each white region.  An entry off the diagonal counts the crossings at which its two
regions meet, each with a sign, and every row has sum zero.  Without the row and the column of one
white region this is the Goeritz matrix of the coloured diagram.

The code of a diagram does not tell how its pieces lie to each other.  Here they lie side by side:
one black region of each piece is its outside, and these are all the same region.

## Main definitions

* `Published3.LinkDiagram.incidenceNumber D χ c`: the incidence number of a crossing.
* `Published3.LinkDiagram.unreducedGoeritzMatrix D χ`: the matrix of all white regions.
* `Published3.LinkDiagram.goeritzMatrix D χ r₀`: the Goeritz matrix, without the region `r₀`.
* `Published3.LinkDiagram.goeritzSignature D χ`: its signature.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The white regions of the colouring `χ` of the link diagram `D`: the regions with a white corner,
and the discs that are bounded by the components without crossings. -/
abbrev WhiteRegion (D : PD) (χ : D.Dart → Bool) : Type :=
  {r : Region D // (∃ d, χ d = false ∧ regionAt D d = r) ∨ ∃ j, loopSide D j false = r}

/-- The **incidence number** `μ(c)` of a crossing `c` of a checkerboard coloured link diagram: `1`
if the `A`-smoothing at `c` joins the two black corners there, and `-1` if it joins the two white
ones.  It does not depend on the directions of the strands.

See more: manolescu-ozsvath-khovanov-knot-floer p.5
Convention: the source gives the sign by a figure; it is fixed here by its formula for the signature, in which the right-handed trefoil has signature `-2`. -/
def incidenceNumber (D : PD) (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ})
    (c : D.Crossing) : ℤ :=
  if IsPositiveEdge D χ c then 1 else -1

/-- The sum of the incidence numbers of the crossings on the boundary of both regions `r` and `s`:
those with a corner in `r` and a corner in `s`. -/
def sharedIncidence (D : PD) (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ})
    (r s : Region D) : ℤ :=
  ∑ c with (∃ i, regionAt D (c, i) = r) ∧ ∃ i, regionAt D (c, i) = s, incidenceNumber D χ c

/-- The matrix `(g_rs)` of all white regions of a checkerboard coloured link diagram, from which the
Goeritz matrix arises.  For two different white regions `r` and `s` the entry `g_rs` is minus the
sum of the incidence numbers of the crossings on the boundary of both, and `g_rr` is minus the sum
of the other entries of its row.

See more: manolescu-ozsvath-khovanov-knot-floer p.5
Convention: the white regions are the index set, in place of the numbers `0, …, n`; crossings with both white corners in one region, which the source excludes, are allowed and do not matter; the pieces of the diagram lie side by side in one black region, one black region of each piece being its outside, so a component without crossings adds a white disc, with a row of zeros. -/
def unreducedGoeritzMatrix (D : PD) (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ}) :
    Matrix (WhiteRegion D χ) (WhiteRegion D χ) ℤ :=
  Matrix.of fun r s =>
    if r = s then ∑ t with t ≠ r, sharedIncidence D χ r.1 t.1 else -sharedIncidence D χ r.1 s.1

/-- The **Goeritz matrix** of the link diagram `D` with the checkerboard colouring `χ`: the matrix
`(g_rs)` of the white regions without the row and the column of the white region `r₀`.

See more: manolescu-ozsvath-khovanov-knot-floer p.5
Convention: the white regions other than `r₀` are the index set, in place of the numbers `1, …, n`. -/
def goeritzMatrix (D : PD) (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ})
    (r₀ : WhiteRegion D χ) : Matrix {r // r ≠ r₀} {r // r ≠ r₀} ℤ :=
  (unreducedGoeritzMatrix D χ).submatrix Subtype.val Subtype.val

/-- The **signature of the Goeritz matrix** of the link diagram `D` with the checkerboard colouring
`χ`.  It is taken on the matrix of all white regions: the constant vectors lie in the kernel of
this matrix, so that leaving out one region, whichever it is, does not change the signature.

See more: manolescu-ozsvath-khovanov-knot-floer p.5
Convention: all white regions are kept, so that none has to be chosen. -/
noncomputable def goeritzSignature (D : PD)
    (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ}) : ℤ :=
  ((unreducedGoeritzMatrix D χ).map (Int.cast : ℤ → ℝ)).signature

end Published3.LinkDiagram
