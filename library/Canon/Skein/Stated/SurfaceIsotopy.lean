import Canon.Skein.Stated.MarkedSurface

/-!
# Isotopies of a marked surface that move edges inwards

A marked surface is glued to another one along an edge, and the result is a surface of the same
kind. The identification of the two surfaces is the identity up to isotopy, but the edge that is
glued lies in the inside afterwards. An isotopy through embeddings that fix the boundary does not
say this, and a mere homotopy says too little: a full twist of an annulus is homotopic to the
identity.

## Main definitions

* `ComplementaryLemmas.SurfaceIsotopy.IsIsotopicToId`: isotopic to the identity, some edges being moved.
* `ComplementaryLemmas.SurfaceIsotopy.FillsToId`: an embedding that becomes the identity when a part of the
  target is filled up.
-/

noncomputable section

open Set
open scoped Manifold

namespace ComplementaryLemmas.SurfaceIsotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F' : Type*} [TopologicalSpace F']

/-- The map `f` is joined to the identity by an isotopy through embeddings of the surface in itself,
in which every edge that is not in `moved` stays in itself. An edge in `moved` may be pushed off the
boundary; the rest of the boundary then stays in the boundary and keeps off that edge, so that the
boundary is not turned round. -/
def IsIsotopicToId (S : ArcMarkedSurface 𝓝 F) (moved : Set S.Edge) (f : C(F, F)) : Prop :=
  (ContinuousMap.id F).HomotopicWith f fun g => Topology.IsEmbedding g ∧
    (∀ c ∉ moved, ∀ t, g (S.edge c t) ∈ range (S.edge c)) ∧
    ∀ e ∈ moved, ∀ x ∈ 𝓝.boundary F \ range (S.edge e), g x ∈ 𝓝.boundary F \ range (S.edge e)

/-- The map `half` is the inclusion of a copy of `S` in a larger surface, with the edge `e` inside.
When the rest of the larger surface is filled up, so that the larger surface becomes `S` again, the
embedding `ι` of `S` in it becomes the identity, up to isotopy. -/
def FillsToId (S : ArcMarkedSurface 𝓝 F) (e : S.Edge) (half ι : C(F, F')) : Prop :=
  ∃ fill : C(F', F), Topology.IsEmbedding fill ∧ IsIsotopicToId S {e} (fill.comp half) ∧
    IsIsotopicToId S ∅ (fill.comp ι)

end ComplementaryLemmas.SurfaceIsotopy
