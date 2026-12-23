/-
The relations between flips in the modular groupoid of a surface (Chekhov and Fock).
-/
import Canon.QuantumTeichmuller.ModularGroupoid
import Canon.QuantumTeichmuller.InnerChekhovFock

/-!
# Relations between flips in the modular groupoid

Chekhov and Fock describe the modular groupoid of a punctured surface by generators, the flips
and the graph symmetries, and relations.  This file states the three relations between flips of
their Proposition 0.1: a flip followed by the flip back is an identity, flips in edges with no
common vertex commute, and the five flips in two edges with one common vertex compose to an
identity (the pentagon relation).

A marked three-valent fat graph embedded in the surface is a marked embedding of an object of the
modular groupoid, a term of `FareySet.MarkedEmbedding a`.  Its edges and vertices are read off the
dual ideal triangulation with indexed edges: the vertices of the graph are the faces of the
triangulation and its edges are the inner edges, a boundary edge having a face on one side only.  An
edge of the graph has two distinct endpoints when the dual edge separates two different faces, that
is, when no corner of a face lies between it and itself, and two different such edges have as many
common vertices as there are corners of faces between them.  The other markings of the same graph
are dual to the re-indexings `T.reindex π` of its triangulation `T`; the relations hold for every
marking of the graphs in them.
-/

namespace QuantumTeichmuller

open CategoryTheory FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- **Pentagon relation for flips** (Chekhov–Fock, Proposition 0.1).  Let `S` be a surface with
universal cover `p : E → S`, Farey set `C` (the cusps of `E`, with their neighbourhood filters
`cusp`) and fundamental group `G`, and let `Γ` be a marked three-valent fat graph embedded in `S`: a
marked embedding of the graph of an object `a` of the modular groupoid.  For embedded marked graphs
`Γ₁` and `Γ₂` write `|Γ₁, Γ₂|` for the morphism `Γ₁.hom Γ₂` of the modular groupoid.  Let
`T = Γ.image` be the ideal triangulation with indexed edges dual to `Γ`.  The edges of `Γ` are the
inner edges of `T`, and an edge of `Γ` has two distinct endpoints when no corner of a face lies
between it and itself; flips are made in such edges only, and that the flipped triangulations exist
is part of the statement.

The relations hold for any choice of marking of the graphs entering them.  The marking of `Γ` is
arbitrary, and a flipped triangulation `T'` stands for every embedded marked graph `Γ'` that is dual
to it up to the indices of the edges: `Γ'.image = T'.reindex π` for some permutation `π` of the
indices.  There are such graphs: the first clause says that every ideal triangulation is dual to an
embedded marked graph.  Whether two triangulations differ by a flip is read before the re-indexing.

* (R.2) For every edge `α` of `Γ` with two distinct endpoints there is a triangulation `Tα`
  obtained from `T` by the flip in `α`, and only one; `T` is obtained from `Tα` by the flip in
  `α`, and it is the only such triangulation; and `|Γ, Γα| ≫ |Γα, Γ|` is an identity for every
  embedded marked graph `Γα` dual to `Tα`.
* (R.4) Let `α ≠ β` be edges of `Γ` with two distinct endpoints and no corner of a face between
  them.  Then there are the flips `Tα` and `Tβ` of `T` in `α` and in `β` and one triangulation
  `Tαβ` obtained both from `Tβ` by the flip in `α` and from `Tα` by the flip in `β`, and
  `|Γαβ, Γα| ≫ |Γα, Γ| = |Γαβ, Γβ| ≫ |Γβ, Γ|` for all embedded marked graphs `Γα`, `Γβ`, `Γαβ`
  dual to `Tα`, `Tβ`, `Tαβ`.
* (R.5) Let `α ≠ β` be edges of `Γ` with two distinct endpoints and exactly one corner of a
  face between them.  Then there are the flips `Tα` and `Tβ` of `T` in `α` and in `β`, the
  triangulation `Tβα` obtained from `Tα` by the flip in `β` and the triangulation `Tαβ` obtained
  from `Tβ` by the flip in `α`, and `Tβα` becomes `Tαβ` by one flip, in its edge `α`, after
  which the indices `α` and `β` come out exchanged.  Moreover, the composite
  `|Γ, Γα| ≫ |Γα, Γβα| ≫ |Γβα, Γαβ| ≫ |Γαβ, Γβ| ≫ |Γβ, Γ|` is an identity for all embedded marked
  graphs `Γα`, `Γβα`, `Γαβ`, `Γβ` dual to `Tα`, `Tβα`, `Tαβ`, `Tβ`.

Catalogue: qt-prop-pentagon-relation-for-flips
Convention: an embedded marked graph is a marked embedding, whose dual ideal triangulation with indexed edges is its image; a common vertex of two edges is a corner of a face between the dual edges; an edge has two distinct endpoints when it is inner with no corner between it and itself; `f ≫ g` is `f` followed by `g`.
First proved or stated (we believe): Penner (1987), The decorated Teichmüller space of punctured surfaces. -/
theorem isFlip_modularHom_comp {ι : Type*} [DecidableEq ι] {a : modularGroupoid G p cusp ι}
    (Γ : MarkedEmbedding a) :
    (∀ T : IdealTriangulation G p cusp ι,
      ∃ (b : modularGroupoid G p cusp ι) (Γ' : MarkedEmbedding b), Γ'.image = T) ∧
    (∀ α : ι, Γ.image.IsInnerEdge α → Γ.image.cornerCount α α = 0 →
      ∃ Tα : IdealTriangulation G p cusp ι, Γ.image.IsFlip Tα α ∧
        (∀ T' : IdealTriangulation G p cusp ι, Γ.image.IsFlip T' α → T' = Tα) ∧
        Tα.IsFlip Γ.image α ∧
        (∀ T' : IdealTriangulation G p cusp ι, Tα.IsFlip T' α → T' = Γ.image) ∧
        ∀ (b : modularGroupoid G p cusp ι) (Γα : MarkedEmbedding b) (π : Equiv.Perm ι),
          Γα.image = Tα.reindex π → Γ.hom Γα ≫ Γα.hom Γ = 𝟙 a) ∧
    (∀ α β : ι, α ≠ β → Γ.image.IsInnerEdge α → Γ.image.cornerCount α α = 0 →
      Γ.image.IsInnerEdge β → Γ.image.cornerCount β β = 0 →
      Γ.image.cornerCount α β = 0 → Γ.image.cornerCount β α = 0 →
      ∃ Tα Tβ Tαβ : IdealTriangulation G p cusp ι,
        Γ.image.IsFlip Tα α ∧ Γ.image.IsFlip Tβ β ∧ Tβ.IsFlip Tαβ α ∧ Tα.IsFlip Tαβ β ∧
        ∀ (b₁ b₂ b₃ : modularGroupoid G p cusp ι) (Γα : MarkedEmbedding b₁)
          (Γβ : MarkedEmbedding b₂) (Γαβ : MarkedEmbedding b₃) (π₁ π₂ π₃ : Equiv.Perm ι),
          Γα.image = Tα.reindex π₁ → Γβ.image = Tβ.reindex π₂ → Γαβ.image = Tαβ.reindex π₃ →
          Γαβ.hom Γα ≫ Γα.hom Γ = Γαβ.hom Γβ ≫ Γβ.hom Γ) ∧
    ∀ α β : ι, α ≠ β → Γ.image.IsInnerEdge α → Γ.image.cornerCount α α = 0 →
      Γ.image.IsInnerEdge β → Γ.image.cornerCount β β = 0 →
      Γ.image.cornerCount α β + Γ.image.cornerCount β α = 1 →
      ∃ Tα Tβ Tβα Tαβ : IdealTriangulation G p cusp ι,
        Γ.image.IsFlip Tα α ∧ Γ.image.IsFlip Tβ β ∧ Tα.IsFlip Tβα β ∧ Tβ.IsFlip Tαβ α ∧
        Tβα.IsFlip (Tαβ.reindex (Equiv.swap α β)) α ∧
        ∀ (b₁ b₂ b₃ b₄ : modularGroupoid G p cusp ι) (Γα : MarkedEmbedding b₁)
          (Γβα : MarkedEmbedding b₂) (Γαβ : MarkedEmbedding b₃) (Γβ : MarkedEmbedding b₄)
          (π₁ π₂ π₃ π₄ : Equiv.Perm ι), Γα.image = Tα.reindex π₁ → Γβα.image = Tβα.reindex π₂ →
          Γαβ.image = Tαβ.reindex π₃ → Γβ.image = Tβ.reindex π₄ →
          Γ.hom Γα ≫ Γα.hom Γβα ≫ Γβα.hom Γαβ ≫ Γαβ.hom Γβ ≫ Γβ.hom Γ = 𝟙 a := sorry

end QuantumTeichmuller
