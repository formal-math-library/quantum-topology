/-
Images of graph claspers under maps that embed a neighbourhood of them.
-/
import Canon.Lemmas.Links2.Clasper.AtlasImage

/-!
# Images of graph claspers

A graph clasper in a 3-manifold `M` is carried to a graph clasper in another 3-manifold `M'` by
every map that embeds an open neighbourhood of it smoothly, with its orientation, in the interior of
`M'`.  Such maps are the orientation-preserving diffeomorphisms, the inclusion of an open part of a
manifold, and the parametrisation of a ball or a handlebody that contains the clasper.

## Main definition

* `Published2.GraphClasper.image G o' γ' φ h`: the image of the graph clasper `G` under the map `φ`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {γ : Set M}

/-- The **image** `φ(G)` of a graph clasper `G` for the set `γ` in the oriented 3-manifold `(M, o)`
under a map `φ` to an oriented 3-manifold `(M', o')`: the leaves, disk-leaves, nodes and edges of
the image are the images of those of `G`.  The map embeds an open neighbourhood `U` of `G` smoothly,
with its orientation, in the interior of `M'`, and takes the points of `γ` in `U`, and no others in
`U`, to points of `γ'`; so the image is a graph clasper for `γ'`.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1
Convention: the source has diffeomorphisms of the whole manifold; here only a neighbourhood of the clasper has to be embedded, and the values of the map elsewhere do not matter. -/
def image (G : Clasper.GraphClasper o γ) (o' : Manifold.Orientation I' M') (γ' : Set M')
    (φ : M → M') (h : ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I' ∞ φ U ∧ InjOn φ U ∧
      ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ)) :
    Clasper.GraphClasper o' γ' where
  numLeaves := G.numLeaves
  numDiskLeaves := G.numDiskLeaves
  numNodes := G.numNodes
  numEdges := G.numEdges
  leaf l := φ '' G.leaf l
  diskLeaf d := φ '' G.diskLeaf d
  node v := φ '' G.node v
  edge e := φ '' G.edge e
  exists_atlas' :=
    let ⟨ends, twist, _, hχ⟩ := G.exists_atlas'
    ⟨ends, twist, exists_isAtlas_image hχ h⟩

end Published2.GraphClasper
