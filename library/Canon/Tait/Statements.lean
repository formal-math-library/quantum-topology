/-
The Tait conjecture on the number of crossings of reduced alternating diagrams of knots and of
links that are not split.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Presents
import Canon.Diagram.Reduced
import Canon.Knot.SplitLink

/-!
# The Tait conjecture on crossing numbers

A reduced alternating diagram of a knot has the least number of crossings among all diagrams of
that knot (Kauffman, Murasugi, Thistlethwaite).  The theorem is stated for knots, as the comparison
of two diagrams of a knot in `ℝ³`, and for links with any number of components that are not split,
as the minimality of one diagram among all of them.  Knots and links are taken up to isotopy: the
diagrams compared with `D` are the diagrams of the links isotopic to the given one.
-/

open scoped Manifold

namespace Tait

/-- Let `K` be a knot in `ℝ³` and `D` a diagram of `K` that is alternating and reduced, that is,
not reducible.  Then `D` has at most as many crossings as any diagram `D'` of the same knot, that
is, of a knot `K'` isotopic to `K`.  The diagrams are codes of plane diagrams, directed by the
knots.

Catalogue: qt-thm-tait-conjecture-minimal-crossing-number-of-alternating-diagr
First proved or stated (we believe): Kauffman (1987), State models and the Jones polynomial; Murasugi (1987), Jones polynomials and classical conjectures in knot theory; Thistlethwaite (1987), A spanning tree expansion of the Jones polynomial. -/
theorem numCrossings_le_of_isDiagramOf
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsotopicB K') (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOf o K) (hD' : D'.IsDiagramOf o' K') (ha : D.IsAlternating)
    (hr : ¬D.IsReducible) :
    D.numCrossings ≤ D'.numCrossings :=
  sorry

/-- Let `L` be a link in `ℝ³` that is not split and `D` a diagram of `L` that is alternating and
reduced, that is, not reducible.  Then `D` attains the least number of crossings among the diagrams
of the link: for every link `L'` isotopic to `L` and every diagram `D'` of `L'`, the number of
crossings of `D` is at most that of `D'`.  The diagrams are codes of plane diagrams, directed by the
links.  The source states the theorem for knots.  These are the links with `n = 1`, and they are
never split, since a split link has a component inside a ball and another one outside it.

Catalogue: qt-thm-tait-conjecture-nonsplit-links
First proved or stated (we believe): Kauffman (1987), State models and the Jones polynomial; Murasugi (1987), Jones polynomials and classical conjectures in knot theory; Thistlethwaite (1987), A spanning tree expansion of the Jones polynomial. -/
theorem numCrossings_le_of_forall_isDiagramOf {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ¬L.IsSplitLink) (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L)
    (ha : D.IsAlternating) (hr : ¬D.IsReducible) :
    ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' → ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' L' →
        D.numCrossings ≤ D'.numCrossings :=
  sorry

end Tait
