/-
Images of generalized framed links under embeddings of punctured surfaces.
-/
import Canon.Lemmas.Links2.RogerYang.Image

/-!
# The image of a generalized framed link

Let `f : S → S'` be an embedding of surfaces, such as a diffeomorphism, and let `V` be the set of
punctures of `S'`.  The punctures of `S` are the points that `f` sends to `V`.  The map
`(x, t) ↦ (f x, t)` of the thickened surfaces carries generalized framed links of `S` to those of
`S'`.

## Main definition

* `Published2.RogerYang.mapLink`: the image of a generalized framed link.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Published2.RogerYang

open Skein.RogerYang

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] {V : Set S'}
  {f : S → S'}

/-- The **image of a generalized framed link** `L` of the punctured surface `S` under an embedding
`f : S → S'` of surfaces: the generalized framed link that consists of the points `(f x, t)` with
`(x, t)` in `L`.

See more: standard textbooks
Convention: an embedding is an injective local diffeomorphism, for instance a diffeomorphism; the punctures of `S` are the points that `f` sends to the punctures `V` of `S'`. -/
def mapLink (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f) (L : Link (f ⁻¹' V)) :
    Link V :=
  ⟨Prod.map f id '' L.1, by
    obtain ⟨n, m, c, a, h, hL⟩ := L.2
    exact ⟨n, m, _, _, h.comp_prodMap hf hinj, by rw [hL, Skein.TangleStack.bandSystemSet_comp]⟩⟩

end Published2.RogerYang
