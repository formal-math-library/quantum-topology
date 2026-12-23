/-
Graph symmetry morphisms of the modular groupoid of a surface (Chekhov and Fock).
-/
import Canon.QuantumTeichmuller.ModularGroupoid

/-!
# Graph symmetries in the modular groupoid

Chekhov and Fock describe the modular groupoid of an open surface by two kinds of generators,
the flips and the graph symmetries.  A symmetry `σ` of a marked three-valent fat graph `Γ`
embedded in the surface turns `Γ` into a marked embedded graph `Γσ`, the same graph with its
edges numbered otherwise, and the *graph symmetry morphism* attached to `σ` is the class
`|Γ, Γσ|` of the pair, an automorphism of the combinatorial type `|Γ|`.

Here the marked embedded graph is given by its dual ideal triangulation with indexed edges, a
term `T` of `FareySet.IdealTriangulation G p cusp ι`, and a symmetry of the graph by a mapping
class that preserves it, through a lift `φ` of the mapping class to the Farey set
(`FareySet.orderNormalizer`): the image `φ • T` is a re-indexing `T.reindex π` of `T`.

## Main definitions

* `FareySet.IdealTriangulation.IsGraphSymmetryHom T φ f`: the automorphism `f` of the type of
  `T` in the modular groupoid is the graph symmetry morphism of the symmetry `φ` of `T`.
-/

open CategoryTheory

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The automorphism `f` of the combinatorial type of `T` in the modular groupoid is the *graph
symmetry morphism* `|Γ, Γσ|`, for the marked three-valent fat graph `Γ` dual to the ideal
triangulation `T` with indexed edges and the symmetry `σ` of `Γ` given by the mapping class
with lift `φ` to the Farey set.

Two conditions are imposed.  The first says that `φ` is a symmetry of the graph: it carries the
triangulation to itself up to the numbering of the edges, so that the image `φ • T` is a
re-indexing `T.reindex π` of `T`; the permutation `π` records how the symmetry moves the edges, the
edge of index `i` going to the edge of index `π i`.  The second says that `f` is the class of the
pair formed by a marked embedding of the graph with image `T` and its composite with the mapping
class, an embedding with image `φ • T`, the marked embedded graph `Γσ`.

See more: chekhov-fock-quantum-teichmuller p.3; chekhov-fock-quantum-teichmuller p.3
Convention: a symmetry of the embedded graph is recorded by a mapping class that preserves it, through a lift `φ` to the Farey set, an element of `FareySet.orderNormalizer`; every numbering of the edges is admitted, as in `FareySet.modularGroupoid`, where the source fixes one for each combinatorial type. -/
def IsGraphSymmetryHom (T : IdealTriangulation G p cusp ι) (φ : orderNormalizer G C)
    (f : T.modularClass ⟶ T.modularClass) : Prop :=
  (∃ π : Equiv.Perm ι, map φ T = T.reindex π) ∧
    ∃ e : MarkedEmbedding T.modularClass, e.image = T ∧ f = e.hom ((φ : MappingClassGroup G C) • e)

end IdealTriangulation

end FareySet
