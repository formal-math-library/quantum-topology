/-
The Lego–Teichmüller game: the relations among moves come from small subsurfaces.
-/
import Canon.FurtherTheory.LocalChange
import Canon.Surface.GraphMarking.Support

/-!
# The relations of the Lego–Teichmüller game

* `FurtherTheory.MarkingClass.isSimplyConnectedWith_localChangeCells`: commutation squares and
  loops in small subsurfaces generate all relations among moves.
-/

open scoped Manifold ContDiff
open Surface

namespace FurtherTheory.MarkingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Bakalov and Kirillov: the relations among moves come from small subsurfaces.**  Let `X` be a
compact connected oriented surface of genus `g` with `n` boundary circles, one marked point on each,
and `2g - 2 + n > 0`.  Consider its decompositions into pairs of pants with seam graphs, up to
isotopy, with an edge for every change inside a subsurface of type `(0, 3)`, `(0, 4)` or `(1, 1)`
and cells along the commutation squares of such changes and along the closed paths supported in
subsurfaces of type `(0, b ≤ 5)` and `(1, b ≤ 2)`.  This complex is connected and simply connected.

A subsurface is a piece of `X` cut along curves of the decompositions, and has the type of this
piece.  Two of its boundary circles may be the two sides of one curve, and then it can fill `X`: a
closed surface of genus 2, cut along a curve that does not separate it, is a subsurface of type
`(1, 2)`.  The closed paths which keep such a curve come from this piece by gluing.  The source too
carries its moves and relations over to glued surfaces (pp. 9, 12, 17), and it glues any two
boundary circles, also of one connected surface (p. 7).  Already the fusion moves of a closed
surface of genus 2 take place in pieces of type `(0, 4)` which fill it.  Every piece consists of a
compact subsurface of `X` of its type and of open collars at the boundary circles of this, by
`RefinedNotions.Markings.exists_compactSubsurface`.

The source names its moves and its relations, among them the pentagon and the two hexagons, and its
theorem says that the named relations suffice.  This is proved here as well: among the twist,
braiding, fusion and S-moves, the commutation squares and the closed paths which spell a named
relation are enough (`AdditionalLemmas.Lego.isSimplyConnectedWith_relatorCells`).

A subsurface is cut out along curves, so two of its boundary circles may lie over one curve, as when
the source carries its relations over to glued surfaces.  Without these subsurfaces the theorem is
false for closed surfaces of genus two (`AdditionalLemmas.Lego.not_isSimplyConnectedWith_embedded`).

Catalogue: qt-thm-w-completeness-of-the-mooreseiberg-relations-for-t
First proved or stated (we believe): Moore, Seiberg (1989), Classical and quantum conformal field theory; Bakalov, Kirillov (1998), On the Lego-Teichmüller game [full proof]; Funar, Gelca (1999), On the groupoid of transformations of rigid structures on surfaces [independent full proof].
See more: bakalov-kirillov-lego-teichmuller-game p.17
See more: bakalov-kirillov-lego-teichmuller-game p.7
Convention: a subsurface is a piece of the surface cut along curves; two of its boundary circles may lie over one curve, as in the source's gluings of moves and relations (pp. 7, 17). -/
theorem isSimplyConnectedWith_localChangeCells (X : ESurface I S) {g n : ℕ}
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    SimpleGraph.IsSimplyConnectedWith (V := MarkingClass X IsPantsTriangle)
      (localChangeCells (Marking.setoid X IsPantsTriangle) Marking.AgreeOutside
        {U | IsOfType U 0 0 3 ∨ IsOfType U 0 0 4 ∨ IsOfType U 1 0 1}
        {U | (∃ b ≤ 5, IsOfType U 0 0 b) ∨ ∃ b ≤ 2, IsOfType U 1 0 b}) :=
  sorry

end FurtherTheory.MarkingClass
