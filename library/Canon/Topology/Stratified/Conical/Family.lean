/-
Families of conically smooth open embeddings.
-/
import Canon.Topology.Stratified.Conical.Space

/-!
# Families of conically smooth open embeddings

A family over a normed space `E` of maps `X → Y` is a map `E × X → Y`; read in the charts it is a
map of a basic with cone-locus `E × ℝ^i`, for which conical smoothness is defined.

## Main definitions

* `Topology.BasicChart.prodMap E φ`: the chart `φ` times `E`.
* `Topology.IsConicallySmoothFamilyOn E S f`: `f` is conically smooth on `S ⊆ E × X`.
* `Topology.IsOpenEmbeddingFamily E f`: `(pr, f)` is a conically smooth open embedding over `E`, an
  isomorphism of stratified spaces onto its image.
-/

open Set

noncomputable section

namespace Topology

/-- The product of a chart with a Euclidean factor in front. -/
def BasicChart.prodMap {X : StratifiedSpace.{0}} (E : Type)
    (φ : BasicChart ConicallySmoothStructure X)
    (z : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) : E × X.carrier :=
  (z.1.1, φ.map (z.1.2, z.2))

variable {X Y : ConicallySmoothStratifiedSpace}

/-- The family `f` is conically smooth on `S`: it is so in the product of every chart of the
source with `E`, read in every chart of the target. -/
def IsConicallySmoothFamilyOn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (E × X.carrier)) (f : E × X.carrier → Y.carrier) : Prop :=
  ∀ φ ∈ X.charts, ∀ ψ ∈ Y.charts,
    ∀ g : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
        EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
      EqOn (ψ.map ∘ g) (f ∘ φ.prodMap E) (φ.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ.map)) →
        conicallySmoothLevel.SmoothOn φ.str ψ.str (E × EuclideanSpace ℝ (Fin φ.dim))
          (EuclideanSpace ℝ (Fin ψ.dim)) (φ.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ.map)) g

/-- The family `f` gives a conically smooth open embedding `E × X → E × Y` over `E`, that is an
isomorphism of stratified spaces onto its image, which is open: it is an open embedding of spaces;
it lies over a map of the posets of strata which is an isomorphism onto its image; it is conically
smooth, and so is its inverse on the image. These are the simplices over `E` of the enriched
category of singular manifolds, with a normed space for the extended simplex.

The map of the posets is asked on each component `C` of `X`, from the strata that `C` meets. So the
strata of different components may come to lie in one stratum, as those of two lines do in a line,
and embeddings of several spaces with disjoint images are one embedding of their disjoint union.
On a connected `X` there is one map of the posets.

As chart images form a basis, a change between overlapping charts is near each point a composite of
changes between nested ones, which the atlas makes conically smooth isomorphisms.

See more: ayala-francis-tanaka-stratified p.8
Convention: `E`: any normed space (extended simplex, origin chosen); open embeddings: isos onto open images; a space is the disjoint union of its components, stratified over the sum of their posets, so each component has its own map of the posets; poset values that no point takes are disregarded; smooth in all chart pairs. -/
def IsOpenEmbeddingFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × X.carrier → Y.carrier) : Prop :=
  IsOpenEmbedding (fun z => (z.1, f z)) ∧
    (∀ x₀ : X.carrier, ∃ base : X.toStratifiedSpace.strat '' connectedComponent x₀ ↪o
        WithUpper Y.toStratifiedSpace.poset,
      ∀ (z : E × X.carrier) (hz : z.2 ∈ connectedComponent x₀),
        Y.toStratifiedSpace.strat (f z) = base ⟨_, mem_image_of_mem _ hz⟩) ∧
    IsConicallySmoothFamilyOn E univ f ∧
    ∀ k : E × Y.carrier → X.carrier, (∀ z, k (z.1, f z) = z.2) →
      IsConicallySmoothFamilyOn E (range fun z => (z.1, f z)) k

end Topology
