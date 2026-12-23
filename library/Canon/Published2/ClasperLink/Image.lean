/-
The image of a link with arc components under a diffeomorphism.
-/
import Canon.Lemmas.Links2.Clasper.LinkImage

/-!
# The image of a link with arcs

## Main definition

* `Published2.ClasperLink.image γ φ h`: the image of the link `γ` under the diffeomorphism `φ`.
-/

open scoped Manifold ContDiff

namespace Published2.ClasperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {a c : ℕ} {P : Fin a × Bool → M} {P' : Fin a × Bool → M'}

/-- The **image** `φ(γ)` of a link `γ` in `M`, with arcs and circles, under a diffeomorphism `φ`
from `M` to `M'`: the arcs and the circles of the image are those of `γ` followed by `φ`.  The end
points of the arcs of `γ` are the marked points `P e`, and those of the arcs of the image are the
marked points `P' e`, so the diffeomorphism has to carry the ones to the others.

See more: standard textbooks -/
noncomputable def image [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] (γ : Clasper.Link I M P c)
    (φ : M ≃ₘ⟮I, I'⟯ M') (h : ∀ e, φ (P e) = P' e) : Clasper.Link I' M' P' c where
  toLink := γ.toLink.map φ φ.contMDiff φ.injective (injective_mfderiv φ)
  arc i t := φ (γ.arc i t)
  arc_zero' i := by rw [γ.arc_zero, h]
  arc_one' i := by rw [γ.arc_one, h]
  arc_contMDiff' i := φ.contMDiff.comp (γ.arc_contMDiff i)
  arc_mfderiv_ne_zero' := mfderiv_comp_ne_zero γ φ
  arc_injective' _ _ _ _ ht := γ.arc_injective (φ.injective ht)
  arc_ne_circle' i t j s hs := γ.arc_ne_circle i t j s (φ.injective hs)
  arc_mem_boundary_iff' := mem_boundary_comp_iff γ φ
  arc_transverse' := exists_transverse_comp γ φ
  circle_mem_interior' j s := (φ.preimage_interior (by simp)).ge (γ.circle_mem_interior j s)

end Published2.ClasperLink
