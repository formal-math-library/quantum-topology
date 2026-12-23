import Canon.Topology.Knot.Polynomial.Jones
import Canon.Topology.Knot.Polynomial.Homfly
import Canon.Topology.Knot.Khovanov.Adequate

namespace Khovanov

namespace PlaneDiagram

variable (D : PlaneDiagram)

/-- Two plane diagrams present the same oriented link: they are joined by a finite chain of
planar isotopies and Reidemeister moves, each taken either way (the equivalence relation generated
by `Isotopic` and `ReidemeisterMove`). Both moves keep the orientations of the components and
may renumber them, so this is the oriented link type with unlabelled components; a knot and its
reverse are not identified by it. Reidemeister's theorem (that this is ambient isotopy of the
links) is not claimed here.
See more: library-support, UNSOURCED: standard notion.
Catalogue: qt-def-link-type-of-a-plane-diagram. -/
def SameLink (D' : PlaneDiagram) : Prop :=
  Relation.EqvGen (fun a b : PlaneDiagram => a.Isotopic b ∨ a.ReidemeisterMove b) D D'

/-- `D` is an unknot diagram: its link type contains a trivial knot diagram (one component, no
crossings). The round circle is one; so is every diagram of the same link type, whatever its
crossings; a diagram with other than one component never is.
See more: library-support, UNSOURCED: standard notion.
Catalogue: qt-def-link-type-of-a-plane-diagram. -/
def IsUnknotDiagram : Prop := ∃ D₀ : PlaneDiagram, D₀.IsTrivialKnot ∧ D.SameLink D₀

/-- `D` is a split diagram: some homeomorphism `h` of `ℝ³ = (ℝ × ℝ) × ℝ` puts the components in a
nonempty set `S` strictly below the plane `z = 0` and the components in the nonempty complement of
`S` strictly above it. Never true with fewer than two components. The homeomorphism need not
preserve orientation, nor be isotopic to the identity, and nothing is asked of it off the link: the
preimage of the plane is the separating surface. Two round circles side by side in one horizontal
plane are split (tilt the height by the first coordinate).
See more: library-support, UNSOURCED: standard notion.
Catalogue: qt-def-split-plane-diagram. -/
def IsSplit : Prop :=
  ∃ (S : Set (Fin D.n)) (h : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)), S.Nonempty ∧ Sᶜ.Nonempty ∧
    (∀ i ∈ S, ∀ t, (h (D.toFun i t)).2 < 0) ∧ (∀ i ∉ S, ∀ t, 0 < (h (D.toFun i t)).2)

end PlaneDiagram

/-- The Jones unknot conjecture (OPEN; a proposition, never asserted): every one-component
diagram whose Jones polynomial is `1` is an unknot diagram. The hypothesis `D.n = 1` cannot be
dropped: the empty diagram has `V = 1` by the decided convention of `jonesPolynomial`.
See more: tuzun-sikora-jones-unknot, Abstract.
Catalogue: qt-def-jones-unknot-conjecture. -/
def JonesUnknotConjecture : Prop :=
  ∀ D : PlaneDiagram, D.n = 1 → D.jonesPolynomial = 1 → D.IsUnknotDiagram

end Khovanov
