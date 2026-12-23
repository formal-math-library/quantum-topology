/-
String-net spaces with a boundary value.
-/
import Canon.BordismPresentation.StringNet.Value
import Canon.Published3.StringNet.NetGraph
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# String-net spaces with a boundary value

The string-net space of an oriented surface with boundary, for a given boundary value, is spanned by
the isotopy classes of the coloured graphs with this boundary value.  Its relations are local: a
combination of graphs that coincide outside an embedded disc is zero when their values in the disc
add up to zero.

## Main definitions

* `Published3.IsNullNet`: a combination of graphs is a null graph.
* `Published3.netRelations`: the subspace of relations.
* `Published3.BoundaryNetSpace`: the string-net space.
* `Published3.BoundaryNetSpace.mk`: the class of a coloured graph.
* `Published3.BoundaryNetSpace.inclusion`: the map induced by an inclusion of surfaces.
-/

open CategoryTheory MonoidalCategory Set BordismPresentation.StringNet

universe w s v u

noncomputable section

namespace Published3

variable {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The isotopy classes of the coloured graphs in `U` with the boundary value `V`. -/
abbrev NetGraph.IsotopyClass (o : OrientedAtlas S) (U : Set S) (V : BoundaryValue S C) :=
  Quot (NetGraph.IsIsotopic (o := o) (U := U) (V := V))

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C]
  (o : OrientedAtlas S) (U : Set S) (V : BoundaryValue S C)

/-- A **null graph**: a combination `x₁G₁ + ⋯ + xₙGₙ` of coloured graphs in `U` with the boundary
value `V`, for which there is an embedded disc such that the graphs cross its boundary in the same
legs, coincide outside it, and have values in it with `x₁⟨G₁⟩ + ⋯ + xₙ⟨Gₙ⟩ = 0`.

See more: juhasz-tqft-via-surgery p.7
See more: kirillov-string-net-turaev-viro p.7
See more: kirillov-string-net-turaev-viro p.6
Convention: a disc is an embedded square; having values on given legs says that the graphs cross its boundary transversally. -/
def IsNullNet (c : NetGraph o U V →₀ k) : Prop :=
  ∃ (n : ℕ) (x : Fin n → k) (G : Fin n → NetGraph o U V) (L : List (Leg C)) (h : ℂ → S)
    (y : Fin n → (𝟙_ C ⟶ legsObj L)),
    IsNetDisc o (U \ V.points) h ∧ (∀ i, HasValue (G i).toGraphData h unitSquare L (y i)) ∧
    (∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare)) ∧
    ∑ i, x i • y i = 0 ∧ c = ∑ i, Finsupp.single (G i) (x i)

/-- The **local relations** between the isotopy classes of coloured graphs in `U` with the boundary
value `V`: the subspace spanned by the null graphs, for all embedded discs.

See more: juhasz-tqft-via-surgery p.7
See more: kirillov-string-net-turaev-viro p.7
See more: kirillov-string-net-turaev-viro p.7 -/
def netRelations : Submodule k (NetGraph.IsotopyClass o U V →₀ k) :=
  (Submodule.span k {c | IsNullNet k o U V c}).map (Finsupp.lmapDomain k k (Quot.mk _))

/-- The **string-net space** `H^string(Σ, V)` of an oriented surface `Σ` with the boundary value
`V`: the formal combinations of isotopy classes of coloured graphs with this boundary value, modulo
the null graphs.

See more: juhasz-tqft-via-surgery p.7
See more: kirillov-string-net-turaev-viro p.7
See more: kirillov-string-net-turaev-viro p.7
Convention: `U` is the surface without its boundary; for any linear pivotal category. -/
abbrev BoundaryNetSpace : Type max w s v u :=
  (NetGraph.IsotopyClass o U V →₀ k) ⧸ netRelations k o U V

namespace BoundaryNetSpace

variable {o U V}

/-- The class `⟨G⟩` of a coloured graph `G` in the string-net space. -/
def mk (G : NetGraph o U V) : BoundaryNetSpace k o U V :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ G) 1)

variable {U' : Set S}

omit [PivotalCategoryB C] [Preadditive C] in
/-- Isotopic graphs are isotopic in every larger surface. -/
theorem isIsotopic_ofSubset (hU : U ⊆ U') (G G' : NetGraph o U V) (h : G.IsIsotopic G') :
    (G.ofSubset hU).IsIsotopic (G'.ofSubset hU) :=
  let ⟨D, p, γ, H, h⟩ := h
  ⟨D, p, γ, fun t => (H t).ofSubset hU, h⟩

variable (o V)

/-- The relations hold in every larger surface. -/
theorem netRelations_le_comap (hU : U ⊆ U') : netRelations k o U V ≤
    (netRelations k o U' V).comap (Finsupp.lmapDomain k k
      (Quot.map (NetGraph.ofSubset hU) (isIsotopic_ofSubset hU))) := by
  rw [netRelations, Submodule.map_span_le]
  rintro _ ⟨n, x, G, L, h, y, hd, hy, ha, hv, rfl⟩
  refine ⟨∑ i, Finsupp.single ((G i).ofSubset hU) (x i), Submodule.subset_span
    ⟨n, x, fun i => (G i).ofSubset hU, L, h, y, ⟨hd.isEmbedding,
      hd.mapsTo.mono_right (sdiff_subset_sdiff_left hU), hd.positive⟩, hy, ha, hv, rfl⟩, ?_⟩
  simp [map_sum, Finsupp.lmapDomain_apply, Quot.map]

/-- The map of string-net spaces that reads a coloured graph in `U` as a graph in the larger surface
`U'`; from a surface without some points to the surface it fills the punctures.

See more: kirillov-string-net-turaev-viro p.9
Convention: for every inclusion of surfaces, with any boundary value. -/
def inclusion (hU : U ⊆ U') : BoundaryNetSpace k o U V →ₗ[k] BoundaryNetSpace k o U' V :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k
    (Quot.map (NetGraph.ofSubset hU) (isIsotopic_ofSubset hU))) (netRelations_le_comap k o V hU)

end BoundaryNetSpace

end Published3
