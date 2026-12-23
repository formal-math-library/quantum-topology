import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Canon.Topology.Knot.Isotopy

namespace FramedLink

/-- `f` is the knot of `L` without its framing. `L` has exactly one component `k`, and the core
`θ ↦ L(θ, ½, ½)` of `k` is `f`, read in `ℝ × ℝ × ℝ` through the coordinates of `ℝ³`:
`L.core k θ = (f θ 0, f θ 1, f θ 2)` for every `θ` in the circle.
The two parametrisations are compared point by point; no reparametrisation of the circle is
allowed here. A link with no component, or with two or more, has no such `f`. A one-component
`L` whose core is not a smooth embedding in the sense of `ParametrizedKnot` (smooth
`t ↦ L(e^{it}, ½, ½)` with nowhere-zero derivative) has none either. The printed knots are
smooth, and such a core is not one of them. This is a choice of this library, not of the print.
The source (§3.5, p. 82) defines the knot underlying a framed knot (its core, forgetting the
framing); that notion is rendered as above.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, §3.5, pdf p. 82.
Catalogue: qt-def-core-knot-of-a-framed-knot. -/
def HasCore (L : FramedLink (ℝ × ℝ × ℝ)) (f : ParametrizedKnot) : Prop :=
  ∃ k : L.ι, (∀ j : L.ι, j = k) ∧ ∀ θ : Circle, L.core k θ = (f θ 0, f θ 1, f θ 2)

/-- Unframed triviality of a framed knot: `L` is a framed knot whose knot without framing is a
trivial knot. That is, `L` has one component, whose core is a parametrized knot `f`
(`FramedLink.HasCore`), and `f` is isotopic to the plane circle of Example 1.1.2
(`ParametrizedKnot.IsUnknot`, the isotopy of Definition 1.2.2; the print's "equivalent" is read
as this isotopy). The framing of `L` (its ribbon, its framing number) is not read.
The print's "knot" in 1.2.4 is an oriented knot, a class of parametrized knots. Here the core is
one parametrized knot, with the orientation of the circle. Not claimed here: that the predicate
changes neither when the core is reparametrised nor when `L` is moved by `FramedLink.Isotopic`.
A link with no component or with several components is never unframed-trivial here.
The source (1.2.4, p. 20) defines the trivial knot as a knot equivalent to the plane circle;
here that is applied to the core of `L`.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, 1.2.4, pdf p. 20.
K′: §3.5, pdf p. 82. The name is this library's, not the print's.
Catalogue: none; auxiliary to qt-def-core-knot-of-a-framed-knot. -/
def IsUnframedUnknot (L : FramedLink (ℝ × ℝ × ℝ)) : Prop :=
  ∃ f : ParametrizedKnot, L.HasCore f ∧ f.IsUnknot

end FramedLink
