/-
The Lego–Teichmüller game: connectivity.
-/
import Canon.FurtherNotions.SeamMoves
import Canon.Surface.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Lego–Teichmüller game

* `Surface.legoGraph_connected`: twist, braiding, fusion and S-moves connect all pants
  decompositions with seams.
-/

open scoped Manifold ContDiff
open FurtherTheory FurtherNotions

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Bakalov and Kirillov: connectivity.**  Let `X` be a compact connected oriented surface of
genus `g` with `n` boundary circles, one marked point on each, and `2g - 2 + n > 0`.  The vertices
of a graph are its markings by pants decompositions with seams, up to isotopy fixing the boundary
pointwise, and the edges are the twist, braiding, fusion and S-moves.  This graph is connected: a
marking exists, and a finite sequence of moves joins any two, so the moves generate the
Lego–Teichmüller groupoid.

Catalogue: qt-thm-w-connectivity-of-the-legoteichmuller-groupoid-und
First proved or stated (we believe): Moore, Seiberg (1989), Classical and quantum conformal field theory; Bakalov, Kirillov (1998), On the Lego-Teichmüller game [full proof]; Funar, Gelca (1999), On the groupoid of transformations of rigid structures on surfaces [independent full proof].
See more: bakalov-kirillov-lego-teichmuller-game p.6
See more: bakalov-kirillov-lego-teichmuller-game p.17
Convention: each pair of pants has the seams of the standard trinion, as markings do by definition on p.6: they bound a disc. Without that our formalisation of the text would fail in Lean: a triangle of seams with one circle on one side and two on the other stays so under all four moves, so on the pants it meets no standard marking. -/
theorem legoGraph_connected (X : ESurface I S) {g n : ℕ} (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) :
    (SimpleGraph.fromRel fun a b : MarkingClass X IsStraightTriangle =>
      ∃ M M' : FurtherTheory.Marking X IsStraightTriangle, ⟦M⟧ = a ∧ ⟦M'⟧ = b ∧
        (IsDehnTwistMove M M' ∨ IsBraidingMove M M' ∨ IsAssociativityMove M M' ∨
          IsSMove M M')).Connected :=
  sorry

end Surface
