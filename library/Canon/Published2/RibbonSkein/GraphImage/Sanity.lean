import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Published2.RibbonSkein.GraphImage
import Canon.Skein.Module.RibbonCoefficients

/-!
# Tests for images of ribbon graphs

The points of the image, functoriality, the inclusion of an open subset, and the round circle of
space, whose image in the 3-sphere is the framed unknot.
-/

namespace Published2.RibbonSkein.GraphImageSanity

universe v u

open CategoryTheory Set Function RibbonGraphB
open scoped Manifold ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''}

/-- Value. The points of the image are the images of the points. -/
theorem support_graphImage (T : InManifold C o) {φ : M → M'} (hφ : ContMDiff I I' ∞ φ)
    (hinj : Injective φ) (ho : o.Preserves o' φ) :
    (graphImage T hφ hinj ho).support = φ '' T.support := by
  rw [InManifold.support_eq_carrier, InManifold.support_eq_carrier]
  rfl

/-- Link. An ambient isotopy carries a ribbon graph onto its image under the last map. -/
theorem isImage_iff (T T' : InManifold C o) {φ : M → M} (hφ : ContMDiff I I ∞ φ)
    (hinj : Injective φ) (ho : o.Preserves o φ) :
    T.IsImage φ T' ↔ T' = graphImage T hφ hinj ho :=
  ⟨fun h => InManifold.ext_figure (Prod.ext h.1 h.2), fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Property. The identity does not move a ribbon graph. -/
theorem graphImage_id (T : InManifold C o) :
    graphImage T contMDiff_id injective_id (Manifold.Orientation.Preserves.id o) = T := by
  refine InManifold.ext_figure (Prod.ext ?_ ?_)
  · refine (image_congr fun z _ => ?_).trans (image_id _)
    simp [mfderiv_id]
  · exact image_id _

/-- Property. The image under a composite is the image of the image. -/
theorem graphImage_comp (T : InManifold C o) {φ : M → M'} (hφ : ContMDiff I I' ∞ φ)
    (hinj : Injective φ) (ho : o.Preserves o' φ) {ψ : M' → M''} (hψ : ContMDiff I' I'' ∞ ψ)
    (hinj' : Injective ψ) (ho' : o'.Preserves o'' ψ) (ho'' : o.Preserves o'' (ψ ∘ φ)) :
    graphImage T (hψ.comp hφ) (hinj'.comp hinj) ho'' =
      graphImage (graphImage T hφ hinj ho) hψ hinj' ho' := by
  refine InManifold.ext_figure (Prod.ext ?_ ?_)
  · refine (image_congr fun z _ => ?_).trans (image_image _ _ _).symm
    rw [mfderiv_comp z.1 (hψ.mdifferentiable (by simp) _) (hφ.mdifferentiable (by simp) _)]
    rfl
  · exact (image_image (fun w => (ψ ∘ w.1, w.2)) (fun w => (φ ∘ w.1, w.2)) T.coupons).symm

/-- Property. Ribbon graphs with the same image are equal. -/
theorem graphImage_injective {φ : M → M'} (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ)
    (ho : o.Preserves o' φ) :
    Injective fun T : InManifold C o => graphImage T hφ hinj ho := by
  intro T T' h
  refine InManifold.ext_figure (Prod.ext ?_ ?_)
  · refine (image_injective.2 ?_) (congrArg InManifold.strands h)
    rintro ⟨x, v, w, X⟩ ⟨y, v', w', Y⟩ hxy
    obtain rfl := hinj (congrArg Sigma.fst hxy)
    obtain ⟨A, hA, -⟩ := ho x
    have h1 := eq_of_heq (Sigma.mk.inj hxy).2
    simp only [Prod.mk.injEq, ← hA, A.injective.eq_iff] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    rfl
  · refine (image_injective.2 ?_) (congrArg InManifold.coupons h)
    rintro ⟨w, f⟩ ⟨w', f'⟩ hw
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hw
    obtain rfl := hinj.comp_left h1
    rfl

/-- Example. A ribbon graph of an open subset `U` is also a ribbon graph of the manifold, with the
same points, directions, framings and colours. -/
theorem strands_graphImage_opens (U : TopologicalSpace.Opens M)
    (T : InManifold C (o.restrictOpens U)) :
    (graphImage T contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves U)).strands =
      {z | ∃ hz : z.1 ∈ U, ⟨⟨z.1, hz⟩, z.2⟩ ∈ T.strands} := by
  ext ⟨x, v⟩
  constructor
  · rintro ⟨⟨y, w⟩, hy, h⟩
    simp only [Manifold.mfderiv_opens_subtype_val] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq h
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    refine ⟨_, h, ?_⟩
    simp only [Manifold.mfderiv_opens_subtype_val]
    rfl

/-- Example. The chart of the 3-sphere carries the round circle of space, a framed circle with the
colour `X`, to the framed unknot. -/
theorem graphImage_roundAnnulus (X : C) (d : Bool) :
    graphImage (spaceGraph (Diagram.roundAnnulus X d)) contMDiff_roundChart injective_roundChart
      preserves_roundChart = roundGraph X d :=
  InManifold.ext_figure (Figure.image_comp id roundChart (Diagram.roundAnnulus X d).figure
    (fun _ _ => mdifferentiableAt_id)
    (fun _ _ => contMDiff_roundChart.mdifferentiableAt (by simp))).symm

end Published2.RibbonSkein.GraphImageSanity
