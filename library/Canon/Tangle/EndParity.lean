/-
Even tangles, after Khovanov, A functor-valued invariant of tangles, §1.
-/
import Canon.Tangle.EndWord

/-!
# Even tangles

A tangle in a box is even when it has an even number of end points on the top face of the box
and an even number of end points on the bottom face.  An `(m, n)`-tangle is a tangle with `2 m`
end points on the top face and `2 n` end points on the bottom face.

## Main definitions

* `TangleB.numTopEnds T`, `TangleB.numBotEnds T`: the numbers of end points of the tangle `T` on
  the top face and on the bottom face of its box.
* `TangleB.IsEven T`: the tangle `T` is even.
-/

namespace TangleB

variable {a c : ℕ}

/-- The number of end points of a tangle on the top face `z = height` of its box: the number of
ends of arcs, the initial point `(i, false)` or the final point `(i, true)` of the `i`-th arc,
that lie at the height of the box. -/
noncomputable def numTopEnds (T : TangleB a c) : ℕ :=
  Nat.card {e : Fin a × Bool // (T.endPoint e).2.2 = T.height}

/-- The number of end points of a tangle on the bottom face `z = 0` of its box. -/
noncomputable def numBotEnds (T : TangleB a c) : ℕ :=
  Nat.card {e : Fin a × Bool // (T.endPoint e).2.2 = 0}

/-- An even tangle: a tangle with an even number of end points on the top face of its box and
an even number of end points on the bottom face.  A tangle with `2 m` end points on the top face
and `2 n` end points on the bottom face is called an `(m, n)`-tangle, so that the even tangles
are the `(m, n)`-tangles for all `m` and `n`.  The tangle comes with its parametrisation, and
the condition depends only on its image.

See more: khovanov-functor-valued-tangles p.2
See more: khovanov-functor-valued-tangles p.27 -/
def IsEven (T : TangleB a c) : Prop :=
  Even T.numTopEnds ∧ Even T.numBotEnds

end TangleB
