/-
The homomorphism of stated skein algebras induced by an embedding of surfaces.
-/
import Canon.Lemmas.Skein.BigonRotation

/-!
# Functoriality of the stated skein algebra

An orientation-preserving embedding `j` of a surface `S` with boundary into a surface `S'` with
boundary carries a boundary edge of `S` into a boundary edge of `S'`.  If it never carries two
edges into one, then the map `(x, t) ↦ (j x, t)` of the thickened surfaces respects the order of
the heights of the ends of a stated tangle, the defining relations of the stated skein algebra and
the stacking of tangles, and it induces a homomorphism of stated skein algebras.  An
orientation-preserving diffeomorphism is an embedding of this kind.

## Main definitions

* `Published2.StatedSkein.IsEdgeEmbedding o o' j`: `j` is an orientation-preserving embedding that
  carries different boundary edges into different boundary edges.
* `Published2.StatedSkein.map h R r`: the induced homomorphism of stated skein algebras.
-/

noncomputable section

namespace Published2.StatedSkein

open Skein
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- The map `j` from the oriented surface `S` to the oriented surface `S'` is an *embedding that
keeps the boundary edges apart*: it is smooth, a homeomorphism onto its image and
orientation-preserving, it sends boundary points to boundary points, so that every boundary edge
of `S` goes into a boundary edge of `S'`, and every boundary edge of `S'` contains the image of at
most one boundary edge of `S`.  The boundary edges are the connected components of the boundary.

See more: costantino-le-stated-skein p.18
See more: costantino-le-stated-skein p.19 -/
def IsEdgeEmbedding (o : Manifold.Orientation I S) (o' : Manifold.Orientation I' S') (j : S → S') :
    Prop :=
  ContMDiff I I' ∞ j ∧ Topology.IsEmbedding j ∧ o.Preserves o' j ∧
    (∀ x ∈ I.boundary S, j x ∈ I'.boundary S') ∧
    ∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
      connectedComponentIn (I'.boundary S') (j x) = connectedComponentIn (I'.boundary S') (j y) →
        connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {j : S → S'}

/-- An embedding that keeps the boundary edges apart induces a homomorphism of stated skein
algebras, which sends the class of a stated tangle to the class of its image. -/
private theorem exists_map (h : IsEdgeEmbedding o o' j) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ F : Skein.StatedSkein o R r →ₐ[R] Skein.StatedSkein o' R r,
      ∀ (T : StatedSurfaceTangle I S) (T' : StatedSurfaceTangle I' S'),
        T'.1.1 = Prod.map j id '' T.1.1 → (∀ l, T'.1.2 l = Prod.map j id '' T.1.2 l) →
          F (Skein.StatedSkein.mk o R r T) = Skein.StatedSkein.mk o' R r T' := by
  obtain ⟨hs, hj, ho, hb, hc⟩ := h
  have h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j :=
    ⟨hs, hj.injective, ho, hb, hb, hc⟩
  obtain ⟨F, hF⟩ := Skein.StatedSkein.exists_algHom_mapEmbedding R r h
  exact ⟨F, fun T T' h1 h2 => (hF T).trans
    (congrArg _ (Subtype.ext (Prod.ext h1.symm (funext fun l => (h2 l).symm))))⟩

/-- The *homomorphism of stated skein algebras induced by an embedding* `j` of the oriented surface
`S` into the oriented surface `S'` that keeps the boundary edges apart
(`Published2.StatedSkein.IsEdgeEmbedding`): the homomorphism of `R`-algebras that sends the class
of every stated tangle of `S` to the class of its image under `(x, t) ↦ (j x, t)`, each end keeping
its state.  For an orientation-preserving diffeomorphism it is an isomorphism.

See more: costantino-le-stated-skein p.18
See more: costantino-le-stated-skein p.19
Convention: only embeddings that keep the boundary edges apart are considered, for which the map is a homomorphism of algebras; r is the source's q^(1/2); S and S' are any oriented manifolds with boundary, thickened by the real line. -/
def map (h : IsEdgeEmbedding o o' j) (R : Type*) [CommRing R] (r : Rˣ) :
    Skein.StatedSkein o R r →ₐ[R] Skein.StatedSkein o' R r :=
  (exists_map h R r).choose

end Published2.StatedSkein
