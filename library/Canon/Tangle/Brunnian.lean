/-
Brunnian tangles, after Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants,
§14.2.1, for the tangles in a box of `Canon.Tangle.Basic`.

Main declaration: `TangleB.IsBrunnian`.
-/
import Canon.Tangle.Isotopy
import Canon.Tangle.Elementary
import Canon.Tangle.EndWord
import Canon.Lemmas.Tangle.EraseArc

/-!
# Brunnian tangles

The standard trivial tangle is the tangle `TangleB.strands w` of parallel vertical strands, one for
each letter of the sign word `w`, which gives their directions. A tangle `γ` in the same box, with
as many components and the same end points, is Brunnian when deleting any one of its components
leaves a tangle that is isotopic, with fixed end points, to the trivial tangle with one of its
strands deleted.

## Main definition

* `TangleB.IsBrunnian w γ`: the tangle `γ` is Brunnian with respect to the trivial tangle
  `TangleB.strands w`.
-/

namespace TangleB

/-- A tangle `γ` is Brunnian, with respect to the trivial tangle `strands w` of parallel vertical
strands with the sign word `w`, when it lies in the box of `strands w`, consists of as many arcs
as `w` has letters, has the same end points as `strands w`, and for each of its arcs `c` there is
a strand `c'` of `strands w` such that `γ` with `c` deleted is fixed-end isotopic to `strands w`
with `c'` deleted.

The trivial tangle `T_n` with `n + 2` components is `strands w` for a word `w` of `n + 2`
letters, and a tangle with `n + 2` components and the `2 (n + 2)` end points of `T_n` has no
closed components, so `γ` is a tangle with `n + 2` arcs and no closed curve. Fixed-end isotopy
does not depend on the numbering or the parametrisation of the arcs. The definition is kept as it
stands for words of fewer than two letters: for the empty word the empty tangle in the box of
width 1 is Brunnian, and for a word of one letter so is every arc with the two end points of the
strand.

See more: cdm-vassiliev-book p.418
Convention: the ball is the box of `strands w`, the trivial tangle `T_n`, for a word `w` of `n + 2` letters; isotopy rel boundary is fixed-end isotopy of oriented tangles up to reparametrisation, which may renumber arcs, so no numbering is fixed; words of fewer than two letters are allowed, same condition.
-/
def IsBrunnian (w : List Bool) (γ : TangleB w.length 0) : Prop :=
  γ.width = (strands w).width ∧ γ.height = (strands w).height ∧
    Set.range γ.endPoint = Set.range (strands w).endPoint ∧
    ∀ i, ∃ i', (γ.eraseArc i).FixedEndIsotopic ((strands w).eraseArc i')

end TangleB
