/-
The combinatorial types of the three-valent fat graphs of a surface and its embedded marked
graphs (Chekhov and Fock).
-/
import Canon.QuantumTeichmuller.ModularGroupoid

/-!
# Combinatorial types of fat graphs and embedded marked graphs

Chekhov and Fock attach two sets to an open oriented surface `S` of finite type.  The first,
`|Γ|(S)`, is the finite set of the combinatorial types of the three-valent fat graphs onto which
`S` retracts.  A numbering of the edges, a *marking*, is fixed once and for all for each type,
and the second set, `Γ(S)`, consists of the embeddings of these marked graphs into `S` up to
isotopy, each recorded by its image with numbered edges.  The mapping class group acts on
`Γ(S)`, and the orbits are the types: `Γ(S)/D(S) = |Γ|(S)`.

Here an embedded three-valent fat graph is given by its dual ideal triangulation.  With its
edges numbered by `ι` it is a term of `FareySet.IdealTriangulation G p cusp ι`, the set of the
lifts of its edges to the Farey set forgets the numbers, and the mapping classes act through
their lifts to the Farey set, the elements of `FareySet.orderNormalizer G C`.

## Main definitions

* `FareySet.GraphType G p cusp ι`: the set `|Γ|(S)` of the combinatorial types.
* `FareySet.IdealTriangulation.graphType`: the combinatorial type of the graph dual to an ideal
  triangulation.
* `FareySet.GraphType.Marking`: the markings of a combinatorial type.
* `FareySet.embeddedGraphs m`: the set `Γ(S)` of the embedded marked graphs, for the choice `m`
  of a marking for every combinatorial type.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] (G : Type*) {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  (p : E → S) (cusp : C → Filter E) (ι : Type*)

/-- Two ideal triangulations are dual to embedded fat graphs of the same combinatorial type when
a symmetry of the Farey set carries the lifted edges of the first onto the lifted edges of the
second, whatever their indices. -/
def graphSetoid : Setoid (IdealTriangulation G p cusp ι) where
  r T T' := ∃ φ : orderNormalizer G C, ∀ s : Sym2 C,
    (IdealTriangulation.map φ T).IsEdge s ↔ T'.IsEdge s
  iseqv :=
    ⟨fun T => ⟨1, fun s => by
        have h : IdealTriangulation.map (1 : orderNormalizer G C) T = T :=
          one_smul (orderNormalizer G C) T
        rw [h]⟩,
      fun {T T'} ⟨φ, h⟩ => ⟨φ⁻¹, fun s => by
        have h1 := h (Sym2.map (φ : Equiv.Perm C) s)
        have h2 : (IdealTriangulation.map φ T).IsEdge (Sym2.map (φ : Equiv.Perm C) s) ↔
            T.IsEdge s := by
          change (T.label (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C)
            (Sym2.map (φ : Equiv.Perm C) s))).isSome ↔ _
          rw [orderNormalizer.map_inv_map]
          exact Iff.rfl
        have h3 : (IdealTriangulation.map φ⁻¹ T').IsEdge s ↔
            T'.IsEdge (Sym2.map (φ : Equiv.Perm C) s) := by
          change (T'.label
            (Sym2.map (((φ⁻¹)⁻¹ : orderNormalizer G C) : Equiv.Perm C) s)).isSome ↔ _
          rw [inv_inv]
          exact Iff.rfl
        exact h3.trans (h1.symm.trans h2)⟩,
      fun {T T' T''} ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨ψ * φ, fun s => by
        have h1 : IdealTriangulation.map (ψ * φ) T =
            IdealTriangulation.map ψ (IdealTriangulation.map φ T) := mul_smul ψ φ T
        have h2 : ∀ U : IdealTriangulation G p cusp ι, (IdealTriangulation.map ψ U).IsEdge s ↔
            U.IsEdge (Sym2.map ((ψ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s) :=
          fun U => Iff.rfl
        rw [h1, ← h' s, h2, h2]
        exact h _⟩⟩

/-- The set `|Γ|(S)` of the *combinatorial types* of the three-valent fat graphs that correspond
to the surface `S` with universal cover `p : E → S`, Farey set `C` (the cusps of `E`, with
neighbourhood filters `cusp`) and fundamental group `G`.  Such a graph, embedded in `S` as a
deformation retract and taken up to isotopy, is dual to an ideal triangulation of `S`, and the
triangulation is recorded by the set of the lifts of its edges to the Farey set.  Two of them
have the same type when a mapping class carries one onto the other: the types are the classes
of the ideal triangulations `T : FareySet.IdealTriangulation G p cusp ι` under the relation that
a symmetry of the Farey set maps the lifted edges of one onto the lifted edges of the other, in
which the indices of the edges play no part.

See more: chekhov-fock-quantum-teichmuller p.2
Convention: an embedded three-valent fat graph is recorded by its dual ideal triangulation, whose edges are indexed by `ι` only to name them: the relation ignores the indices, and with `ι` not of the cardinality of the set of edges of an ideal triangulation of the surface there is no type; mapping classes act through their lifts to the Farey set, the elements of `FareySet.orderNormalizer`. -/
def GraphType : Type _ :=
  Quotient (graphSetoid G p cusp ι)

variable {G p cusp ι}

/-- The combinatorial type of the embedded fat graph dual to an ideal triangulation: its class
in `|Γ|(S)`, which does not depend on the indices of the edges. -/
def IdealTriangulation.graphType (T : IdealTriangulation G p cusp ι) : GraphType G p cusp ι :=
  Quotient.mk (graphSetoid G p cusp ι) T

/-- The *markings* of a combinatorial type `t`: the fat graphs of type `t` with a numbering of
their edges, up to isomorphism.  They are the objects of the modular groupoid, the classes of
the ideal triangulations with indexed edges under the mapping classes, that are classes of
triangulations of type `t`.  Two numberings of the edges of one graph give the same marking
exactly when a symmetry of the graph carries one to the other. -/
abbrev GraphType.Marking (t : GraphType G p cusp ι) : Type _ :=
  {a : modularGroupoid G p cusp ι //
    ∃ T : IdealTriangulation G p cusp ι, T.graphType = t ∧ T.modularClass = a}

/-- The set `Γ(S)` of the *embedded marked graphs* of the surface, for a choice `m`, made once
and for all, of a marking `m t` for every combinatorial type `t` in `|Γ|(S)`.  Its elements are
the embeddings into the surface, up to isotopy, of the marked three-valent fat graphs chosen by
`m`, each recorded by its image with numbered edges: they are the ideal triangulations `T` with
indexed edges whose class under the mapping classes is the marking chosen for the combinatorial
type of `T`.  The mapping classes map the set to itself, every combinatorial type is the type
of an element, and two elements of the same type differ by a mapping class: the orbits of the
mapping classes on `Γ(S)` are the elements of `|Γ|(S)`.

See more: chekhov-fock-quantum-teichmuller p.2
See more: chekhov-fock-quantum-teichmuller p.3; chekhov-fock-quantum-teichmuller p.3
Convention: an embedded marked graph is recorded by its image with numbered edges, the dual ideal triangulation with indexed edges; a marking of a type is a numbering of the edges of a graph of that type up to the symmetries of the graph, an object of `FareySet.modularGroupoid` over the type; the action of the mapping classes need not be free. -/
def embeddedGraphs (m : ∀ t : GraphType G p cusp ι, t.Marking) :
    Set (IdealTriangulation G p cusp ι) :=
  {T | T.modularClass = (m T.graphType).1}

end FareySet
