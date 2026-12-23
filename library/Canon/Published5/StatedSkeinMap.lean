/-
The linear map of stated skein algebras induced by an embedding of surfaces.
-/
import Canon.Lemmas.Published5.StatedSkeinMap.HeightRelations

/-!
# The linear map of stated skein algebras induced by an embedding

Let `f : S → S'` be an orientation-preserving embedding of surfaces with boundary that sends every
boundary edge of `S` into a boundary edge of `S'`; several edges of `S` may go to one edge of `S'`.
A stated tangle of `S` has an image in `S'`, which lies over the image of its diagram.  The heights
of the ends are arranged as follows: ends over one edge of `S` keep their order, and of two ends
over different edges of `S` that come to lie over one edge of `S'` the later one, in the direction
of the boundary, is the higher one.  So the image of a tangle in the positive order is in the
positive order.  The image is unique up to isotopy, and the pictures in the defining relations of
the stated skein algebra go to pictures of the same kind.  So there is a linear map `f_*` of stated
skein algebras which sends the class of every stated tangle to the class of its image.

## Main definitions

* `Published5.IsEdgeEmbedding o o' f`: `f` is an orientation-preserving embedding of surfaces that
  sends boundary edges into boundary edges.
* `Published5.IsOrderedImage o' f T T'`: the stated tangle `T'` is the image of `T`.
* `Published5.statedSkeinMap h R r`: the linear map `f_*` of stated skein algebras.

## Main statements

* `Published5.existsUnique_linearMap`: there is exactly one such map.
* `Published5.statedSkeinMap_mk`: it sends the class of a stated tangle to the class of its image.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S']

/-- The map `f : S → S'` of surfaces with boundary is an orientation-preserving *embedding that
sends boundary edges into boundary edges*, for the orientations `o` of `S` and `o'` of `S'`: it is
smooth, injective and orientation preserving, and it sends the boundary of `S` into the boundary of
`S'`.  The boundary edges are the connected components of the boundary, so `f` sends each of them
into one.  Several edges of `S` may go to one edge of `S'`, except to a compact one, a circle, along
which they would have no order.  The edges of a punctured bordered surface are lines, so for such a
surface `S'` the exception is void. -/
def IsEdgeEmbedding (o : Manifold.Orientation (𝓡∂ 2) S) (o' : Manifold.Orientation (𝓡∂ 2) S')
    (f : S → S') : Prop :=
  ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f ∧ Function.Injective f ∧ o.Preserves o' f ∧
    (∀ x ∈ (𝓡∂ 2).boundary S, f x ∈ (𝓡∂ 2).boundary S') ∧
    ∀ x ∈ (𝓡∂ 2).boundary S, ∀ y ∈ (𝓡∂ 2).boundary S,
      IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S') (f x)) →
        connectedComponentIn ((𝓡∂ 2).boundary S') (f x) =
          connectedComponentIn ((𝓡∂ 2).boundary S') (f y) →
        connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y

/-- The stated tangle `T'` of `S'` is *the image, with the ends in order,* of the stated tangle `T`
of `S` under the map `f : S → S'`.  That is, there is a smooth function `φ` on `S × ℝ` whose
derivative in the height is positive, such that the map `(x, t) ↦ (f x, φ (x, t))` of the thickened
surfaces carries the bands of `T` to the bands of `T'`, and the ends with each state to the ends
with this state.  So `T'` lies over the image of the diagram of `T`.  Moreover, for points `p` and
`q` of `T` over the boundary of `S`:

* if they lie over one boundary edge of `S` and `p` is lower than `q`, then the image of `p` is
  lower than that of `q`;
* if they lie over different boundary edges of `S` and the image of `p` comes before the image of
  `q` on a boundary edge of `S'`, in the direction that the orientation `o'` induces on the
  boundary, then the image of `p` is lower than that of `q`. -/
def IsOrderedImage (o' : Manifold.Orientation (𝓡∂ 2) S') (f : S → S')
    (T : StatedSurfaceTangle (𝓡∂ 2) S) (T' : StatedSurfaceTangle (𝓡∂ 2) S') : Prop :=
  ∃ φ : S × ℝ → ℝ, ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ ∧
    (∀ x t, 0 < deriv (fun s => φ (x, s)) t) ∧
    T'.1.1 = heightMap f φ '' T.1.1 ∧ (∀ l, T'.1.2 l = heightMap f φ '' T.1.2 l) ∧
    ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, p.1 ∈ (𝓡∂ 2).boundary S → q.1 ∈ (𝓡∂ 2).boundary S →
      (connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1 → p.2 < q.2 → φ p < φ q) ∧
      (connectedComponentIn ((𝓡∂ 2).boundary S) p.1 ≠
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1 →
          BoundaryPrecedes o' (f p.1) (f q.1) → φ p < φ q)

variable {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'} {f : S → S'}

/-- An embedding that sends boundary edges into boundary edges is an embedding of marked surfaces
without marked points. -/
theorem IsEdgeEmbedding.isMarkedEmbedding (h : IsEdgeEmbedding o o' f) :
    IsMarkedEmbedding o o' ∅ ∅ f :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ hx => hx.elim, fun _ hx => hx.elim⟩

/-- If different boundary edges of `S` go to different boundary edges of `S'`, then the image of a
stated tangle under the map `(x, t) ↦ (f x, t)`, which keeps all heights, is its image with the ends
in order. -/
theorem isOrderedImage_mapEmbedding
    (h : IsMarkedEmbedding o o' ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S') f)
    (T : StatedSurfaceTangle (𝓡∂ 2) S) : IsOrderedImage o' f T (T.mapEmbedding h) :=
  ⟨Prod.snd, contMDiff_snd, fun _ t => by simp, rfl, fun _ => rfl, fun p _ q _ hp hq =>
    ⟨fun _ => id, fun hne hpq => absurd (h.component _ hp _ hq
      (connectedComponentIn_eq (mem_connectedComponentIn_of_precedes hpq).2)) hne⟩⟩

/-- The image of a stated tangle for a height function is its image with the ends in order. -/
theorem isOrderedImage_heightImage (h : IsMarkedEmbedding o o' ∅ ∅ f) {φ : S × ℝ → ℝ}
    (hφ : IsHeightFunction o' f φ) (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    IsOrderedImage o' f T (heightImage h hφ T) :=
  ⟨φ, hφ.1, hφ.2.1, rfl, fun _ => rfl, fun p _ q _ hp hq =>
    ⟨fun e hlt => ((hφ.2.2 p.1 hp q.1 hq).1 e p.2).trans_lt (hφ.strictMono q.1 hlt),
      fun e hpq => ((hφ.2.2 p.1 hp q.1 hq).2 e).2 hpq p.2 q.2⟩⟩

variable [T2Space S] [SecondCountableTopology S] [T2Space S'] [SecondCountableTopology S']

/-- **The linear map induced by an embedding.**  There is exactly one linear map of stated skein
algebras that sends the class of every stated tangle to the class of its image. -/
theorem existsUnique_linearMap (h : IsEdgeEmbedding o o' f) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃! F : StatedSkein o R r →ₗ[R] StatedSkein o' R r,
      ∀ T T', IsOrderedImage o' f T T' → F (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T' := by
  obtain ⟨φ, hφ⟩ := exists_isHeightFunction o' h.isMarkedEmbedding h.2.2.2.2
  obtain ⟨F, hF⟩ := exists_linearMap h.isMarkedEmbedding hφ R r
  refine ⟨F, fun T T' hT => ?_, fun G hG => StatedSkein.linearMap_ext o R r fun T =>
    (hG T _ (isOrderedImage_heightImage _ hφ T)).trans (hF T).symm⟩
  obtain ⟨ψ, hψ, hd, hB, he, hle⟩ := hT
  exact (hF T).trans (StatedSkein.mk_eq_of_isotopic
    (heightImage_isotopicB_of_ordered h.isMarkedEmbedding hφ hψ hd hle hB he))

/-- The linear map `f_*` of stated skein algebras induced by an orientation-preserving embedding
`f : S → S'` of surfaces with boundary that sends boundary edges into boundary edges: the linear map
from the stated skein algebra of `S` to the stated skein algebra of `S'`, over the commutative ring
`R` at the unit `r`, that sends the class of every stated tangle of `S` to the class of its image in
`S'` (`Published5.IsOrderedImage`).  There is exactly one, by `Published5.existsUnique_linearMap`.

The image of a tangle whose ends are in the positive order, the higher the later along each boundary
edge, is the tangle over the image of its diagram whose ends are in the positive order.  If several
edges of `S` go to one edge of `S'`, then `f_*` need not be a homomorphism of algebras.

See more: costantino-le-stated-skein p.19
Convention: r is the source's q^(1/2); S and S' are any oriented surfaces with boundary, thickened by the real line; at most one boundary component of S may go into a compact boundary component of S', of which punctured bordered surfaces have none. -/
def statedSkeinMap (h : IsEdgeEmbedding o o' f) (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein o R r →ₗ[R] StatedSkein o' R r :=
  Classical.choose
    (p := fun F : StatedSkein o R r →ₗ[R] StatedSkein o' R r => ∀ T T',
      IsOrderedImage o' f T T' → F (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T')
    (existsUnique_linearMap h R r).exists

/-- The linear map induced by an embedding sends the class of a stated tangle to the class of its
image. -/
theorem statedSkeinMap_mk (h : IsEdgeEmbedding o o' f) (R : Type*) [CommRing R] (r : Rˣ)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} {T' : StatedSurfaceTangle (𝓡∂ 2) S'}
    (hT : IsOrderedImage o' f T T') :
    statedSkeinMap h R r (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T' :=
  Classical.choose_spec (existsUnique_linearMap h R r).exists T T' hT

end Published5
