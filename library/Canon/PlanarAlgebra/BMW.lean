/-
The planar algebra BMW of V. F. R. Jones, Planar algebras I, Example 2.4: labels and relations.
-/
import Canon.PlanarAlgebra.Tangle
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Set.Defs

/-!
# The planar algebra BMW: labels and relations

The planar algebra BMW is presented on two labels `R` and `Q` for boxes with two end points
above and two below.  Thought of as the two crossings of a pair of strings, they satisfy the
relations of regular isotopy of link diagrams together with Kauffman's exchange relation, with
two parameters: `a`, which is invertible, and `x`, which is any element of the ring of scalars
and may be zero.

## Main definitions

* `PlanarAlgebraB.BMW.Label`: the two labels.
* `PlanarAlgebraB.BMW.place`: a label put on two neighbouring strings of a tangle.
* `PlanarAlgebraB.BMW.relations`: the relations, as elements of the spaces of linear combinations
  of labelled tangles that are to vanish.
-/

namespace PlanarAlgebraB

namespace BMW

/-- The labels of the planar algebra BMW: two labels `R` and `Q`, both for boxes with two end
points above and two below.

See more: jones-planar-algebras-i p.31 -/
inductive Label : ℕ → Type
  | R : Label 2
  | Q : Label 2
  deriving DecidableEq

/-- The cup above the cap on the first two strings. -/
def cupCap : List (Slice Label) :=
  [Slice.cup 0, Slice.cap 0]

/-- A box on the first two strings after a half turn: its first upper end point has become its
last lower one. -/
def halfTurn {k : ℕ} (l : Label k) : List (Slice Label) :=
  [Slice.cap 0, Slice.cap 1, Slice.box 2 l, Slice.cup 3, Slice.cup 2]

/-- The slices of a label placed on the strings `i` and `i + 1`, counted from 0, all other
strings being straight: the box itself when `i` is even, and the box after a quarter turn
clockwise, between a cap and a cup, when `i` is odd. -/
def placeWord {k : ℕ} (l : Label k) (i : ℕ) : List (Slice Label) :=
  if i % 2 = 0 then [Slice.box i l] else [Slice.cap (i + 2), Slice.box (i + 1) l, Slice.cup i]

/-- The label `l` placed on the strings `i` and `i + 1` of the tangle of `n` straight strings:
upright when the region on the left of string `i` is unshaded, and after a quarter turn
otherwise, so that the region on the left of the box is unshaded in both cases.

See more: jones-planar-algebras-i p.32
Convention: strings are counted from 0 and the far-left region is unshaded, so the box is upright for even i; for odd i it is turned clockwise, its first upper end point becoming the upper end point of string i + 1; when the strings i and i + 1 are not among the n strings the value is the identity tangle. -/
def place {k : ℕ} (l : Label k) (n i : ℕ) : TangleB Label false n n :=
  if h : Valid false n (placeWord l i) n then TangleB.ofWord (placeWord l i) h else 1

variable {K : Type*} [CommRing K]

/-- The relations of BMW as lists of weighted words of slices: the entry `(j, l)` says that the
sum over `(c, w)` in `l` of `c` times the `j`-tangle `w` vanishes.  The parameter `a` is a unit,
its inverse being needed, and `x` is any scalar. -/
def relationList (a : Kˣ) (x : K) : List (ℕ × List (K × List (Slice Label))) :=
  [(2, [(1, [Slice.box 0 Label.R]), (-1, halfTurn Label.R)]),
   (2, [(1, [Slice.box 0 Label.Q]), (-1, halfTurn Label.Q)]),
   (2, [(1, [Slice.box 0 Label.R, Slice.box 0 Label.Q]), (-1, [])]),
   (2, [(1, [Slice.box 0 Label.Q, Slice.box 0 Label.R]), (-1, [])]),
   (2, [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.box 2 Label.Q, Slice.cup 1]), (-1, cupCap)]),
   (2, [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.box 2 Label.R, Slice.cup 1]), (-1, cupCap)]),
   (1, [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 1]), (-(a : K), [])]),
   (1, [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 0]), (-(a : K), [])]),
   (1, [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 1]), (-((a⁻¹ : Kˣ) : K), [])]),
   (1, [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 0]), (-((a⁻¹ : Kˣ) : K), [])]),
   (3, [(1, Slice.box 0 Label.Q :: (placeWord Label.Q 1 ++ [Slice.box 0 Label.R])),
        (-1, placeWord Label.Q 1 ++ Slice.box 0 Label.R :: placeWord Label.R 1)]),
   (2, [(1, [Slice.box 0 Label.R]), (1, [Slice.box 0 Label.Q]), (-x, []), (-x, cupCap)])]

/-- The linear combination of `j`-tangles given by a list of weighted words of slices; a word
that is not a `j`-tangle contributes nothing. -/
noncomputable def combination (j : ℕ) (l : List (K × List (Slice Label))) :
    MonoidAlgebra K (TangleB Label false j j) :=
  (l.map fun cw =>
    if h : Valid false j cw.2 j then MonoidAlgebra.single (TangleB.ofWord cw.2 h) cw.1 else 0).sum

/-- The relations of the planar algebra BMW with parameters `a`, an invertible scalar, and `x`,
any scalar: pairs of a size `j` and a linear combination of labelled `j`-tangles that is to
vanish.  In words:

* (i) `R` and `Q` are unchanged by a half turn, and `R` above `Q`, as well as `Q` above `R`, is
  the pair of straight strings;
* (ii) `R` beside `Q`, as well as `Q` beside `R`, with the two inner upper end points joined
  and the two inner lower end points joined, is the cup above the cap;
* (iii) `R` with its two right end points joined and `Q` with its two lower end points joined
  are `a` times a string, and the same with `R` and `Q` exchanged are `a⁻¹` times a string; the
  string enters the box at its first upper end point, and leaves it at its first lower end point
  when the right end points are joined, at its second upper end point, from where it is led
  round the right of the box, when the lower end points are joined;
* (iv) on three strings, `Q` on the left above `Q` on the right above `R` on the left equals
  `Q` on the right above `R` on the left above `R` on the right, the boxes on the right being
  placed as in `place`;
* (v) `R + Q` is `x` times the sum of the pair of straight strings and the cup above the cap.

See more: jones-planar-algebras-i p.31, jones-planar-algebras-i p.32
Convention: the drawings of (i) to (iv) are read as described in words above; the scalars form any commutative ring, the source taking the complex numbers; `x` is not assumed invertible, and for `x = 0` relation (v) reads `R + Q = 0`. -/
def relations (a : Kˣ) (x : K) : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) :=
  {r | ∃ p ∈ relationList a x, r = ⟨p.1, combination p.1 p.2⟩}

end BMW

end PlanarAlgebraB
