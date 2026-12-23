/-
The interior of the 4-ball with discs scooped out.
-/
import Canon.Kirby.Dotted

/-!
# The open hollow ball

An unlink in the 3-sphere whose components carry dots bounds disjoint flat discs in the 4-ball. To
scoop these discs out of the ball attaches a 1-handle for each of them. In standard position the
discs are parallel, and the result is `Kirby.hollowBall`.

## Main definition

* `openHollowBall S ε`: the interior of the 4-ball without neighbourhoods of the discs.
-/

namespace Published2.DottedLink

/-- The **open hollow ball**: the interior of the 4-ball after disjoint flat discs have been scooped
out of it. The discs are `{(z, w) | w = a}` for `a` in the finite set `S`, in the coordinates
`ℝ⁴ = ℂ²`, and their open neighbourhoods `{(z, w) | ‖w - a‖ < ε}` are removed.

See more: gompf-scharlemann-thompson-property-2r p.19
Convention: the discs bound an unlink in standard position; the pair `(S, ε)` is a `Kirby.IsDotConfiguration`, so that the neighbourhoods are disjoint and meet the sphere in solid tori. -/
def openHollowBall (S : Set ℂ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  interior (Kirby.hollowBall S ε)

end Published2.DottedLink
