/-
The two-complex of markings with all moves supported in small subsurfaces.
-/
import Canon.Surface.Marking
import Canon.Surface.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# The complex of markings

Grothendieck's principle for the Lego–Teichmüller game, as recalled by Bakalov and Kirillov: the
surfaces of level `3g - 3 + n ≤ 1` carry the generators and those of level `≤ 2` the relations,
everything else being obtained by gluing.  The complex below is this principle in seam form.  Its
vertices are the markings up to isotopy, its edges join two markings that differ only inside a
piece of type `(0, 3)`, `(0, 4)` or `(1, 1)`, and cells are attached along squares of moves with
disjoint supports and along loops supported in a piece of type `(0, b)`, `b ≤ 5`, or `(1, b)`,
`b ≤ 2`.  The named moves are particular edges; the graph of these alone is `Surface.legoGraph`.

## Main definitions

* `Surface.Marking.IsAdapted M U`, `Surface.Marking.AgreeOutside U M M'`.
* `Surface.moveGraph X`: the moves; `Surface.moveCells X`: the cells.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

namespace Marking

/-- The open set `U`, the interior of a subsurface, is *adapted* to the marking `M`: it is a
component of the surface cut along some of the curves of `M`, so it is made of pairs of pants
of `M` glued along the curves inside it.

See more: bakalov-kirillov-lego-teichmuller-game p.17
Convention: a subsurface is connected and recorded by its interior; two of its boundary circles may lie over one curve, and its type (h, b) is read from the interior, a surface of genus h with b punctures. -/
def IsAdapted (M : Marking X) (U : Set S) : Prop :=
  ∃ D ⊆ M.curves, IsCutComponent I D U

/-- The markings `M` and `M'` agree outside `U`: `U` is adapted to both and outside it they
have the same curves, points and seams. -/
def AgreeOutside (U : Set S) (M M' : Marking X) : Prop :=
  M.IsAdapted U ∧ M'.IsAdapted U ∧
    {c ∈ M.curves | ¬ c ⊆ U} = {c ∈ M'.curves | ¬ c ⊆ U} ∧
    M.points \ U = M'.points \ U ∧ M.seams \ seamsIn M.seams U = M'.seams \ seamsIn M'.seams U

/-- A move may be supported in `U`: its type is `(0, 3)`, `(0, 4)` or `(1, 1)`, the stable types
`(g, n)` of level `3g - 3 + n` at most one. -/
def IsMovePiece (U : Set S) : Prop :=
  IsOfType U 0 0 3 ∨ IsOfType U 0 0 4 ∨ IsOfType U 1 0 1

/-- A relation may be supported in `U`: its type is `(0, b)` with `b ≤ 5` or `(1, b)` with
`b ≤ 2`, which among the stable types are those of level at most two. -/
def IsRelationPiece (U : Set S) : Prop :=
  (∃ b ≤ 5, IsOfType U 0 0 b) ∨ ∃ b ≤ 2, IsOfType U 1 0 b

end Marking

variable (X) in
/-- The **graph of moves** on the markings up to isotopy, the moves of level at most one
propagated by gluing: two different classes are joined when they have representatives that agree
outside one subsurface of type `(0, 3)`, `(0, 4)` or `(1, 1)`, which then consists of one or two
pairs of pants of either marking.  The named moves B, A, S and the Dehn twists are moves of this
kind; a move and its inverse give one edge.  This generalises the edges of the maximal complex of
the source: every named move is an edge here, and on standard markings every edge is a path of
named moves.

See more: bakalov-kirillov-lego-teichmuller-game p.3
See more: bakalov-kirillov-lego-teichmuller-game p.16
Convention: all moves of level ≤ 1 (p.3), not only the named ones of p.16 (`Surface.legoGraph`): an edge is any change of marking inside one piece of type (0, 3), (0, 4) or (1, 1), as the completeness theorem takes it; undirected, on seam-form vertices with no distinguished edge. -/
def moveGraph : SimpleGraph (MarkingClass X) :=
  SimpleGraph.fromRel fun a b => ∃ (M M' : Marking X) (U : Set S),
    M.toClass = a ∧ M'.toClass = b ∧ Marking.IsMovePiece U ∧ Marking.AgreeOutside U M M'

variable (X) in
/-- The **cells of the complex of markings**, the relations of level at most two propagated by
gluing: the closed edge paths along which two-cells are attached.  They are

* the commutation squares `M, M₁, M₁₂, M₂, M`: for suitable representatives and two subsurfaces
  of the types of moves with disjoint interiors `U₁`, `U₂`, which may be neighbours along a cut,
  `M` and `M₁`, and also `M₂` and `M₁₂`, agree outside `U₁`, while `M` and `M₂`, and also `M₁`
  and `M₁₂`, agree outside `U₂`; so inside `U₁` the corner `M₂` is as `M` and `M₁₂` as `M₁`:
  parallel steps make the same change;
* the closed paths whose vertices all have representatives which agree outside one subsurface
  of type `(0, b)` with `b ≤ 5` or `(1, b)` with `b ≤ 2`.

A relation among named moves supported in one such subsurface, as the pentagon of fusions is, is a
cell of the second kind; the family is wider than the list of named relations.

See more: bakalov-kirillov-lego-teichmuller-game p.3
See more: bakalov-kirillov-lego-teichmuller-game p.17
Convention: all relations of level ≤ 2 (p.3), not only p.17's named ones: squares of moves in pieces U₁, U₂ with disjoint interiors (U are interiors: pieces may share a cut) and any loop, trivial ones too, in one piece of type (0, b ≤ 5) or (1, b ≤ 2); one representative per vertex occurrence. -/
def moveCells (a : MarkingClass X) : Set ((moveGraph X).Walk a a) :=
  {p | (∃ (M M₁ M₁₂ M₂ : Marking X) (U₁ U₂ : Set S),
      Marking.IsMovePiece U₁ ∧ Marking.IsMovePiece U₂ ∧ Disjoint U₁ U₂ ∧
      Marking.AgreeOutside U₁ M M₁ ∧ Marking.AgreeOutside U₁ M₂ M₁₂ ∧
      Marking.AgreeOutside U₂ M M₂ ∧ Marking.AgreeOutside U₂ M₁ M₁₂ ∧
      p.support = [M.toClass, M₁.toClass, M₁₂.toClass, M₂.toClass, M.toClass]) ∨
    ∃ (U : Set S) (l : List (Marking X)), Marking.IsRelationPiece U ∧
      p.support = l.map Marking.toClass ∧
      ∀ M ∈ l, ∀ M' ∈ l, Marking.AgreeOutside U M M'}

end Surface
