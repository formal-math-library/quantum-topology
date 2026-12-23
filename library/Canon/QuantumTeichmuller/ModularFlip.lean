/-
Flips in the modular groupoid of a surface.
-/
import Canon.QuantumTeichmuller.ModularGroupoid

/-!
# Flips in the modular groupoid

Chekhov and Fock describe the modular groupoid of a surface by generators and relations, and
the generators are the flips and the graph symmetries.  A flip is a morphism `|Γ, Γα|` in which
the embedded graph `Γα` arises from the marked three-valent graph `Γ` by contracting the edge
`α` and expanding the four-valent vertex so obtained in the other direction.  In the dual
picture a marked three-valent graph is an ideal triangulation with indexed edges, and the move
replaces the edge `α` by the other diagonal of the square formed by the two faces along it.

## Main definitions

* `FareySet.IsModularFlip`: a morphism of the modular groupoid is a flip.
-/

open CategoryTheory

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The morphism `f` of the modular groupoid is a *flip*: it is the class `|T, Tα|` of a pair of
ideal triangulations with indexed edges in which `Tα` is obtained from `T` by the diagonal
exchange at the edge of some index `α`, the edges of `Tα` being indexed in any way.  For the
dual marked three-valent graphs this says that `Tα` arises from `T` by contracting the edge `α`
to a four-valent vertex and expanding that vertex in the other direction.  No marking of the
new graph is specified: every re-indexing `Tα.reindex π` of the exchanged triangulation gives a
flip, so that several morphisms out of the type of `T` are flips at the same edge.

See more: chekhov-fock-quantum-teichmuller p.3
See more: fock-goncharov-moduli-local-systems p.47
Convention: marked fat graphs embedded in the surface are the dual ideal triangulations with indexed edges, on which contracting an edge and expanding the other way is the diagonal exchange `FareySet.IdealTriangulation.IsFlip`; every numeration is admitted, as in `FareySet.modularGroupoid`, where the source fixes one for each combinatorial type. -/
def IsModularFlip {a b : modularGroupoid G p cusp ι} (f : a ⟶ b) : Prop :=
  ∃ (T Tα : IdealTriangulation G p cusp ι) (α : ι) (π : Equiv.Perm ι),
    T.IsFlip Tα α ∧ T.IsModularHom (Tα.reindex π) f

end FareySet
