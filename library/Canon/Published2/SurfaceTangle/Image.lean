/-
The image of a tangle of a surface under a diffeomorphism of surfaces.
-/
import Canon.Lemmas.Links2.SurfaceTangle.Diffeomorph
import Canon.Published2.SurfaceTangle

/-!
# Images of tangles under diffeomorphisms of surfaces

A diffeomorphism of surfaces carries the framed tangles of one thickened surface to those of the
other.  On isotopy classes this gives the maps of skein modules induced by diffeomorphisms, and the
action of the mapping class group of a surface on its skein modules.

## Main definition

* `Published2.SurfaceTangle.image f T`: the image of the tangle `T` under the diffeomorphism `f`.
-/

open scoped Manifold ContDiff

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace H' S'] [IsManifold I' ∞ S'] {L : Type*}

/-- The **image of a tangle** of the surface `S` under a diffeomorphism `f` from `S` onto the
surface `S'`.  The points of its bands, and those of its ends with each label, are the images of the
points of the given tangle under the map `(x, t) ↦ (f x, t)` of the thickened surfaces.

See more: korinman-stated-skein-survey p.4
See more: korinman-stated-skein-survey p.5
Convention: `f` need not preserve orientations, and it is the case of a diffeomorphism among the embeddings of the source; every end keeps its label, from any type `L`. -/
def image (f : S ≃ₘ^∞⟮I, I'⟯ S') (T : SurfaceTangle I S L) : SurfaceTangle I' S' L :=
  ⟨(Prod.map f id '' T.1.1, fun l => Prod.map f id '' T.1.2 l), by
    have h := T.2.image_diffeomorph f
    rwa [f.image_boundary (by simp)] at h⟩

end Published2.SurfaceTangle
