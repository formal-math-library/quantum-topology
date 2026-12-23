import Canon.Published2.NoncrossingChords
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# The Kauffman bracket of stacked chords

Finitely many chords of a disc without common ends, each at a height of its own, form a relative
framed link in the cylinder over the disc. Such a link is written as the list of its chords from top
to bottom.

## Main definitions

* `Published2.KauffmanBracket.IsChordBracket A v`: the function `v` of the lists of chords satisfies
  the relations of the Kauffman bracket.
-/

namespace Published2.KauffmanBracket

open NoncrossingChords

variable {P R V : Type*} [CircularOrder P] [CommRing R] [AddCommGroup V] [Module R V]

/-- A function `v` of the stacked chords of a disc, listed from the highest to the lowest one, with
values in a module, is a **Kauffman bracket** of them if it respects the relations of the relative
Kauffman bracket skein module of the disc: two chords which do not cross may exchange their heights
when one lies directly below the other, and a crossing is resolved by the skein relation. A resolved
crossing leaves two chords and no circle, so there is no relation for a trivial component.

See more: przytycki-fundamentals-kbsm p.5
See more: przytycki-fundamentals-kbsm p.14
Convention: the ends of the chords lie in a set of points of the circle, numbered counterclockwise as the disc is seen from above; a list in which a point is the end of two chords is no diagram, and a function of the diagrams is extended by zero to such lists. -/
structure IsChordBracket (A : Rˣ) (v : List (Sym2 P) → V) : Prop where
  /-- Chords which do not cross may exchange their heights. -/
  exchange (l l' : List (Sym2 P)) (c d : Sym2 P) (h : IsNoncrossing ![c, d]) :
    v (l ++ c :: d :: l') = v (l ++ d :: c :: l')
  /-- The chord from `a` to `c` passes directly over the chord from `b` to `d`. -/
  resolve (l l' : List (Sym2 P)) (a b c d : P) (h : sbtw a b c) (h' : sbtw c d a) :
    v (l ++ s(a, c) :: s(b, d) :: l') =
      A • v (l ++ s(b, c) :: s(d, a) :: l') + A⁻¹ • v (l ++ s(a, b) :: s(c, d) :: l')

end Published2.KauffmanBracket
