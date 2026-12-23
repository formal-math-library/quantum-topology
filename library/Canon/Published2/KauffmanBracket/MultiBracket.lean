/-
The Kauffman multi-bracket of framed links of space.
-/
import Canon.Export.Skein.ColouredLink
import Canon.Published2.KauffmanBracket.Space

/-!
# The Kauffman multi-bracket of framed links of space

A framed link of `ℝ³` whose components are coloured by polynomials is an element of the Kauffman
bracket skein module of `ℝ³`, and the Kauffman bracket gives it a value.  For a diagram with the
blackboard framing it is `LinkPoly.multiBracketAt`.

## Main definition

* `Published2.KauffmanBracket.multiBracket A P b`: the value of the framed link parametrised by the
  bands `b`, with the colours `P`.
-/

open Polynomial

noncomputable section

namespace Published2.KauffmanBracket

variable {R : Type*} [CommRing R]

/-- The **Kauffman multi-bracket** of a framed link of `ℝ³` with `n` components, at the colours
`P 0, …, P (n - 1)`: on monomials `z ^ k i` it is the Kauffman bracket of the framed link in which
the `i`-th component is replaced by `k i` parallel copies, and it is linear in each colour.

See more: detcherry-kalfagianni-yang-tv-volume p.5
Convention: the link is given by bands `b i` that parametrise its components, as in `Export.IsBandParametrisation`, and other maps get the defaults of `Export.colouredLink`; `ℝ³` is the 3-sphere of the source without a point; the variable `A` is any unit of any commutative ring. -/
def multiBracket (A : Rˣ) {n : ℕ} (P : Fin n → R[X])
    (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : R :=
  spaceBracket A (Export.colouredLink (Manifold.Orientation.euclidean 3) A P b)

end Published2.KauffmanBracket
