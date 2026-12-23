/-
The linear map of stated skein modules induced by an embedding of surfaces that carries several
boundary edges into one.
-/
import Canon.Lemmas.Links2.StatedSkein.OrderedEmbedding

/-!
# Ordered embeddings of surfaces and the stated skein module

An embedding of surfaces with boundary may carry several boundary edges into one boundary edge.
To carry a stated tangle along, one has to say which of its ends come to lie above the others: the
edges with a common image are put in an order, and the ends over a lower edge are moved below the
ends over a higher one.  The class of the image does not depend on how this is done, and it
defines a linear map of the stated skein modules.

## Main definitions

* `Published2.StatedSkein.IsOrderedEmbedding o o' ρ j`: `j` is an embedding of surfaces, and the
  function `ρ` orders the boundary edges which `j` carries into one edge.
* `Published2.StatedSkein.IsOrderedImage ρ j T T'`: the stated tangle `T'` is an image of the
  stated tangle `T`, with its ends in the order given by `ρ`.
* `Published2.StatedSkein.orderedMap h R r`: the induced linear map of stated skein modules.

## Main statements

* `Published2.StatedSkein.existsUnique_orderedMap`: there is exactly one linear map that sends the
  class of every stated tangle to the class of its images.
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

/-- The map `j` from the oriented surface `S` to the oriented surface `S'` is an *embedding* and
the function `ρ` *orders the boundary edges with a common image*.

* `j` is smooth, a homeomorphism onto its image and orientation-preserving, and it sends boundary
  points to boundary points.  So it carries every boundary edge of `S`, a connected component of
  the boundary, into a boundary edge of `S'`; several edges may go into one.
* `ρ` has one value on every boundary edge of `S`, and its values on different edges which `j`
  carries into one edge are different.  Of two such edges the one with the smaller value is the
  lower one.

See more: korinman-stated-skein-survey p.3
Convention: the boundary arcs are the connected components of the boundary; the total order of the arcs with a common image is given by real numbers. -/
def IsOrderedEmbedding (o : Manifold.Orientation I S) (o' : Manifold.Orientation I' S')
    (ρ : S → ℝ) (j : S → S') : Prop :=
  ContMDiff I I' ∞ j ∧ Topology.IsEmbedding j ∧ o.Preserves o' j ∧
    (∀ x ∈ I.boundary S, j x ∈ I'.boundary S') ∧
    (∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
      connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y → ρ x = ρ y) ∧
    ∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
      connectedComponentIn (I'.boundary S') (j x) = connectedComponentIn (I'.boundary S') (j y) →
        ρ x = ρ y → connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y

/-- The stated tangle `T'` of `S'` is an *ordered image* of the stated tangle `T` of `S` under the
map `j`, for the order of the boundary edges given by `ρ`: it is the image of `T`, each end
keeping its state, under a map `(x, t) ↦ (j x, t + g x)` of the thickened surfaces which moves the
ends into order.  Here `g` is a smooth function on `S` with one value on every boundary edge, so
that the ends over one edge keep their order, and if `j` carries two edges into one, then all ends
over the lower edge come to lie below all ends over the higher edge. -/
def IsOrderedImage (ρ : S → ℝ) (j : S → S') (T : StatedSurfaceTangle I S)
    (T' : StatedSurfaceTangle I' S') : Prop :=
  ∃ g : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧
    (∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
      connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y → g x = g y) ∧
    (∀ p ∈ T.1.1, ∀ q ∈ T.1.1, p.1 ∈ I.boundary S → q.1 ∈ I.boundary S →
      connectedComponentIn (I'.boundary S') (j p.1) =
        connectedComponentIn (I'.boundary S') (j q.1) →
      ρ p.1 < ρ q.1 → p.2 + g p.1 < q.2 + g q.1) ∧
    T'.1.1 = (fun p => (j p.1, p.2 + g p.1)) '' T.1.1 ∧
    ∀ l, T'.1.2 l = (fun p => (j p.1, p.2 + g p.1)) '' T.1.2 l

variable [T2Space S] [SigmaCompactSpace S] {o : Manifold.Orientation I S}
  {o' : Manifold.Orientation I' S'} {ρ : S → ℝ} {j : S → S'}

/-- There is exactly one linear map of stated skein modules that sends the class of every stated
tangle to the class of its ordered images. -/
theorem existsUnique_orderedMap (h : IsOrderedEmbedding o o' ρ j) (R : Type*) [CommRing R]
    (r : Rˣ) :
    ∃! F : Skein.StatedSkein o R r →ₗ[R] Skein.StatedSkein o' R r,
      ∀ (T : StatedSurfaceTangle I S) (T' : StatedSurfaceTangle I' S'),
        IsOrderedImage ρ j T T' →
          F (Skein.StatedSkein.mk o R r T) = Skein.StatedSkein.mk o' R r T' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h : IsMarkedEmbedding o o' ∅ ∅ j := ⟨h1, h2.injective, h3, h4, by simp, by simp⟩
  obtain ⟨F, hF⟩ := Skein.StatedSkein.exists_linearMap_shear h h5 h6 R r
  refine ⟨F, fun T T' ⟨g, hg1, hg2, hg3, hg4, hg5⟩ => hF T T' g hg1 hg2 hg3 hg4 hg5, fun G hG =>
    Skein.StatedSkein.linearMap_ext o R r fun T => ?_⟩
  obtain ⟨T', g, hg1, hg2, hg3, hg4, hg5⟩ := StatedTangle.exists_image_shear h h5 h6 T
  rw [hG T T' ⟨g, hg1, hg2, hg3, hg4, hg5⟩, hF T T' g hg1 hg2 hg3 hg4 hg5]

/-- **The linear map induced by an ordered embedding of surfaces**: the map from the stated skein
module of `S` to the stated skein module of `S'` that sends the class of every stated tangle to
the class of its image, with the ends in the given order.  It is the linear map of
`Published2.StatedSkein.existsUnique_orderedMap`.  If `j` carries two edges into one, it need not
be a homomorphism of algebras.

See more: korinman-stated-skein-survey p.4
See more: korinman-stated-skein-survey p.5
See more: costantino-le-stated-skein p.18
Convention: the map is linear only; `r` is the square root of the source's `A`; the surfaces are thickened by the real line. -/
def orderedMap (h : IsOrderedEmbedding o o' ρ j) (R : Type*) [CommRing R] (r : Rˣ) :
    Skein.StatedSkein o R r →ₗ[R] Skein.StatedSkein o' R r :=
  (existsUnique_orderedMap h R r).choose

end Published2.StatedSkein
