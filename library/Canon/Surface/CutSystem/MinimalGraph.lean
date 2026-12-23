/-
The graph of minimal cut systems of an extended surface.
-/
import Canon.Surface.CrossOnce
import Canon.Surface.ESurfaceCutSystem

/-!
# Minimal cut systems and generalised S̄-moves

`Surface.CutSystem.moveGraph` has for edges the graph of Hatcher and Thurston of a closed surface,
on isotopy classes of curves.  Bakalov and Kirillov use the same graph for an extended surface,
which may have boundary and several pieces: its vertices are the minimal cut systems, each taken as
a family of cuts up to isotopy, and its edges exchange one cut for a curve crossing it once.

## Main definitions

* `FurtherTheory.CutGraph.IsSBarMove X s t`: a generalised S̄-move.
* `FurtherTheory.CutGraph.minimalGraph X`: the graph on the minimal cut systems.

`Canon/Surface/CutSystem/MoveGraph/Sanity.lean` compares it with `Surface.CutSystem.moveGraph`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CutGraph

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A *generalised S̄-move* leads from a cut system `s` of an e-surface to a cut system `t` when
some family of cuts of `s` turns into one of `t` on replacing a cut `c` by a curve `c'` that
crosses `c` once.  The new family being a cut system, `c'` lies in the interior and meets no
other cut.

See more: bakalov-kirillov-lego-teichmuller-game p.25
See more: bakalov-kirillov-lego-teichmuller-game p.23
Convention: crossing once is topological, `Surface.CrossOnce`, the cuts being topological curves; that the new family is again a cut system is part of the move. -/
def IsSBarMove (X : ESurface I S) (s t : X.CutSystem) : Prop :=
  ∃ (C : Set (Set S)) (hC : X.IsCutSystem C) (c c' : Set S)
    (hC' : X.IsCutSystem (insert c' (C \ {c}))),
    c ∈ C ∧ CrossOnce c c' ∧ ESurface.CutSystem.mk C hC = s ∧
      ESurface.CutSystem.mk (insert c' (C \ {c})) hC' = t

/-- The *graph of minimal cut systems* of an e-surface, with or without boundary: a vertex is a
cut system up to isotopy without removable cuts, and two are joined by an edge when a generalised
S̄-move leads from one to the other.  It is the one-skeleton of Bakalov and Kirillov's complex of
minimal cut systems.

See more: bakalov-kirillov-lego-teichmuller-game p.25
Convention: the one-skeleton of the complex of minimal cut systems (its vertices and edges alone, as an undirected simple graph; the relations are another datum, for closed surfaces `Surface.CutSystem.cells`); moves are reversible, and a move of a system to itself gives no edge. -/
def minimalGraph (X : ESurface I S) : SimpleGraph {s : X.CutSystem // s.IsMinimal} :=
  SimpleGraph.fromRel fun s t => IsSBarMove X s.1 t.1

end FurtherTheory.CutGraph
