/-
The image of a Heegaard diagram under a diffeomorphism of its surface.
-/
import Canon.Lemmas.Links2.VelocityMap
import Canon.Lemmas.Surface.DiscType
import Canon.Published2.LinkFloer.Diagram

/-!
# Images of Heegaard diagrams

A diffeomorphism from the surface of a Heegaard diagram to another Riemann surface carries the
circles and the basepoints along, and gives a diagram on the other surface.

## Main definitions

* `Published2.DiagramImage.pointedImage`: the image of a pointed diagram.
* `Published2.DiagramImage.linkImage`: the image of a diagram with basepoints of two kinds.
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.DiagramImage

/-- If every component of the complement of a set contains exactly one point of a family, the same
holds for their images under a homeomorphism. -/
private theorem existsUnique_component {S T ι : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (e : T ≃ₜ S) {A : Set T} {w : ι → T} (h : ∀ p ∉ A, ∃! m, w m ∈ connectedComponentIn Aᶜ p) :
    ∀ q ∉ e '' A, ∃! m, e (w m) ∈ connectedComponentIn (e '' A)ᶜ q := by
  intro q hq
  obtain ⟨p, rfl⟩ := e.surjective q
  have hp : p ∉ A := fun h => hq (mem_image_of_mem e h)
  simpa only [← image_compl_eq e.bijective, ← e.image_connectedComponentIn (s := Aᶜ) hp,
    e.injective.mem_set_image] using h p hp

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The **image of the pointed Heegaard diagram** `D` under the diffeomorphism `e` from its surface
to the Riemann surface `S`: the diagram on `S` whose circles are the composites of those of `D` with
`e` and whose basepoints are the images of those of `D`.

See more: ozsvath-szabo-holomorphic-disks p.6 ; jtz-naturality-mapping-class p.109
Convention: the surface `S` is oriented by its own complex structure; when `e` preserves orientation, as in the source, the image presents the same three-manifold as `D`, otherwise the same one with the other orientation. -/
noncomputable def pointedImage (D : PointedDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) :
    PointedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := S
  nonemptySurface := D.nonemptySurface.map e
  isOfType := D.isOfType.of_homeomorph e.toHomeomorph
  lower i := e ∘ D.lower i
  upper j := e ∘ D.upper j
  w m := e (D.w m)
  lower_isSmoothEmbedding i := (D.lower_isSmoothEmbedding i).diffeomorph_comp e
  upper_isSmoothEmbedding j := (D.upper_isSmoothEmbedding j).diffeomorph_comp e
  lower_disjoint i i' h := by
    simp only [range_comp]
    exact disjoint_image_of_injective e.injective (D.lower_disjoint h)
  upper_disjoint j j' h := by
    simp only [range_comp]
    exact disjoint_image_of_injective e.injective (D.upper_disjoint h)
  transverse i j s t h := VelocityMap.transverse_comp (D.lower_isSmoothEmbedding i).contMDiff
    (D.upper_isSmoothEmbedding j).contMDiff e (e.injective h) (D.transverse i j s t (e.injective h))
  w_injective := e.injective.comp D.w_injective
  w_notMem m h := D.w_notMem m (by
    simpa [range_comp, ← image_iUnion, ← image_union, e.injective.mem_set_image] using h)
  lower_component := by
    simp only [range_comp, ← image_iUnion]
    exact existsUnique_component e.toHomeomorph D.lower_component
  upper_component := by
    simp only [range_comp, ← image_iUnion]
    exact existsUnique_component e.toHomeomorph D.upper_component

/-- The **image of the diagram** `D` **with basepoints of two kinds** under the diffeomorphism `e`
from its surface to the Riemann surface `S`: the image of the pointed diagram together with the
images of the second basepoints.  With one basepoint of each kind this is the image of a doubly
pointed diagram of a knot.

See more: ozsvath-szabo-knot-invariants p.8
Convention: as for `pointedImage`. -/
noncomputable def linkImage (D : LinkFloer.LinkDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) : LinkFloer.LinkDiagram where
  toPointedDiagram := pointedImage D.toPointedDiagram e
  z m := e (D.z m)
  basepoint_injective := by
    have h := e.injective.comp D.basepoint_injective
    rwa [Sum.comp_elim] at h
  lower_component_z := by
    change ∀ p ∉ ⋃ i, range (e ∘ D.lower i),
      ∃! m, e (D.z m) ∈ connectedComponentIn (⋃ i, range (e ∘ D.lower i))ᶜ p
    simp only [range_comp, ← image_iUnion]
    exact existsUnique_component e.toHomeomorph D.lower_component_z
  upper_component_z := by
    change ∀ p ∉ ⋃ i, range (e ∘ D.upper i),
      ∃! m, e (D.z m) ∈ connectedComponentIn (⋃ i, range (e ∘ D.upper i))ᶜ p
    simp only [range_comp, ← image_iUnion]
    exact existsUnique_component e.toHomeomorph D.upper_component_z

end Published2.DiagramImage
