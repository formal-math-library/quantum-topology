/-
Words of flips and the identification of the edges of the graphs that they relate.
-/
import Canon.QuantumTeichmuller.ModularGroupoid

/-!
# Words of flips

For a flip at an edge `α` of an embedded three-valent fat graph the edges of the two graphs are
identified: in the dual ideal triangulations the new diagonal goes with the old one and every
other arc goes with itself.  Along a word of flips these identifications are composed, so that a
word in the edges of the first graph names a graph, up to the numbering of its edges, together
with a bijection between its edges and those of the first graph.

## Main definitions

* `FareySet.IdealTriangulation.IsFlipWord`: a marked embedded graph is one of the graphs named
  by a word of flips, with a given identification of edges.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

namespace IdealTriangulation

/-- For a marked graph `Γ` embedded in the surface, given by the dual triangulation `T`, and a
word `l = [α₁, …, αₙ]` in the indices of its edges, `T.IsFlipWord l T' e` says that `T'` is one
of the marked graphs written `Γ^{α₁ ⋯ αₙ}` and that `e` is the identification of edges given by
this word of flips: the edge of index `j` of `T'` corresponds to the edge of index `e j` of `T`.

A diagonal exchange `U.IsFlip V α` replaces one arc by another and keeps all the others, so if
`V` lists the new arc under `α` and each other arc under its index in `U`, equal indices in `U`
and `V` are exactly corresponding edges.  The word is read from the right: `αₙ` is exchanged
first and `α₁` last, each letter being the name, carried along so far, of an edge of the current
triangulation.  The result of these exchanges may then be numbered in any way, which is `e`:
the numbering of `T'` is unrelated to the identification.  The empty word names `Γ` itself; a
word with a letter at an edge that cannot be exchanged when its turn comes names no graph.

See more: chekhov-fock-quantum-teichmuller p.3
See more: chekhov-fock-quantum-teichmuller p.3
Convention: marked fat graphs embedded in the surface up to isotopy are the dual ideal triangulations with indexed edges, as in `FareySet.modularGroupoid`, the index being the number of the marking; `T'.label s = some j` corresponds to the index `e j` of `T`; the source writes the same letter for corresponding edges. -/
def IsFlipWord (T : IdealTriangulation G p cusp ι) :
    List ι → IdealTriangulation G p cusp ι → Equiv.Perm ι → Prop
  | [], T', e => T' = T.reindex e
  | α :: l, T', e => ∃ U V, T.IsFlipWord l U 1 ∧ U.IsFlip V α ∧ T' = V.reindex e

end IdealTriangulation

end FareySet
