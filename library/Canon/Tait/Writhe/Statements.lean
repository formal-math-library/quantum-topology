/-
The Tait conjecture on the crossing number and the writhe of reduced alternating diagrams.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Presents
import Canon.Diagram.Reduced

/-!
# The writhe of reduced alternating diagrams

Two reduced alternating diagrams of the same oriented link have the same number of crossings and
the same writhe (Kauffman, Murasugi, Thistlethwaite).  The link is taken up to isotopy: the two
diagrams are diagrams of two isotopic links.
-/

open scoped Manifold

namespace Tait

/-- Let `L` and `L'` be isotopic oriented links in `ℝ³`, that is, two links of one oriented link
type, let `D` be a diagram of `L` and `D'` a diagram of `L'`, both alternating and both reduced,
that is, without nugatory crossings.  Then `D` and `D'` have the same number of crossings and the
same writhe: the number of positive crossings minus the number of negative crossings is the same
for both.  The diagrams are codes of plane diagrams, directed by the links.

Catalogue: qt-thm-twist-number-invariance-reduced-alternating-diagrams
First proved or stated (we believe): Murasugi (1987), Jones polynomials and classical conjectures in knot theory. II [writhe]; Thistlethwaite (1988), Kauffman's polynomial and alternating links [writhe]; Kauffman (1987), State models and the Jones polynomial [crossing number, also Murasugi and Thistlethwaite]. -/
theorem writhe_eq_of_isDiagramOf {n : ℕ}
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsotopicB L') (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L') (ha : D.IsAlternating)
    (ha' : D'.IsAlternating) (hr : D.IsReduced) (hr' : D'.IsReduced) :
    D.numCrossings = D'.numCrossings ∧ D.writhe o = D'.writhe o' :=
  sorry

end Tait
