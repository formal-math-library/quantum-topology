import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Surface.PlaneMaps
import Canon.Published2.MarkedSurface.ArcImage

/-!
# Tests for the image of an ideal arc

* The images under the identity and under a composite: the automorphisms of a marked surface act on
  its ideal arcs.
* Isotopic arcs have isotopic images. An arc lies in the interior of the surface, or on its
  boundary, exactly when its image does.
* The half-turn of the plane that exchanges `p` and `q` carries the segment from `p` to `q` to the
  segment from `q` to `p`.
-/

namespace Published2.MarkedSurface.ArcImageTest

open Set Module
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' ∞ S'']
  {o : Manifold.Orientation I S} {M : Set S} {o' : Manifold.Orientation I' S'} {M' : Set S'}
  {o'' : Manifold.Orientation I'' S''} {M'' : Set S''}
  (γ δ : {γ : C(unitInterval, S) // IsSmoothIdealArc I M γ})

/-- The identity carries every arc to itself. -/
theorem arcImage_refl : (Iso.refl o M).arcImage γ = γ :=
  rfl

/-- The image under a composite is the image of the image. -/
theorem arcImage_trans (f : Iso o M o' M') (g : Iso o' M' o'' M'') :
    (f.trans g).arcImage γ = g.arcImage (f.arcImage γ) :=
  rfl

/-- The inverse isomorphism carries the image of an arc back to the arc. -/
theorem arcImage_symm (f : Iso o M o' M') : f.symm.arcImage (f.arcImage γ) = γ :=
  Subtype.ext (ContinuousMap.ext fun t => f.toDiffeomorph.symm_apply_apply (γ.1 t))

variable {γ δ}

/-- Isotopic arcs have isotopic images, so an isomorphism carries isotopy classes of arcs to isotopy
classes of arcs. -/
theorem arcIsotopic_arcImage (f : Iso o M o' M') (h : ArcIsotopic M γ.1 δ.1) :
    ArcIsotopic M' (f.arcImage γ).1 (f.arcImage δ).1 :=
  h.elim fun F => ⟨{
    (ContinuousMap.Homotopy.refl (f.toDiffeomorph.toHomeomorph : C(S, S'))).comp F.toHomotopy with
    prop' := fun t => Iso.isIdealArc_comp (F.prop' t) }⟩

/-- An arc lies in the interior of the surface, its ends excepted, exactly when its image does. -/
theorem isInteriorArc_arcImage_iff (f : Iso o M o' M') :
    IsInteriorArc I' M' (f.arcImage γ).1 ↔ IsInteriorArc I M γ.1 :=
  f.isInteriorArc_comp_iff

/-- An arc lies on the boundary of the surface exactly when its image does. -/
theorem isBoundarySegment_arcImage_iff (f : Iso o M o' M') :
    IsBoundarySegment I' M' (f.arcImage γ).1 ↔ IsBoundarySegment I M γ.1 :=
  f.isBoundarySegment_comp_iff

end General

section Plane

/-- The segment from `p` to `q` in the plane. -/
noncomputable def segment (p q : ℂ) : C(unitInterval, ℂ) where
  toFun t := p + (t : ℝ) • (q - p)

/-- The segment between two points of the plane is a smooth ideal arc when its ends are marked. -/
theorem isSmoothIdealArc_segment {p q : ℂ} (h : p ≠ q) :
    IsSmoothIdealArc 𝓘(ℝ, ℂ) {p, q} (segment p q) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have hs : ContDiff ℝ ∞ fun t : ℝ => p + t • (q - p) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hi : Function.Injective (segment p q) := fun s t hst =>
    Subtype.ext (smul_left_injective ℝ (sub_ne_zero.2 h.symm) (add_left_cancel hst))
  have h0 : segment p q 0 = p := by simp [segment]
  have h1 : segment p q 1 = q := by simp [segment]
  refine ⟨⟨Or.inl h0, Or.inr h1, fun t ht h' => ?_,
    ((segment p q).continuous.isClosedEmbedding hi).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal⟩,
    (Manifold.contMDiff_comp_subtypeVal_Icc hs).contMDiffOn, fun t _ =>
      Manifold.injective_mfderiv_comp_subtypeVal_Icc t (hd t).differentiableAt
        ((hd t).deriv.symm ▸ sub_ne_zero.2 h.symm)⟩
  rcases h' with h' | h'
  · exact ht.1.ne' (hi (h'.trans h0.symm))
  · exact ht.2.ne (hi (h'.trans h1.symm))

/-- The half-turn of the plane that exchanges `p` and `q` carries the segment from `p` to `q` to the
segment from `q` to `p`. -/
theorem exists_arcImage_segment (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) {p q : ℂ} (h : p ≠ q) :
    ∃ f : Iso (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q},
      (f.arcImage ⟨segment p q, isSmoothIdealArc_segment h⟩).1 = segment q p :=
  ⟨⟨⟨(Homeomorph.subLeft (p + q)).toEquiv, Surface.Plane.contMDiff_subLeft _,
    Surface.Plane.contMDiff_subLeft_symm _⟩, Surface.Plane.preserves_subLeft w _,
    Surface.Plane.subLeft_image_pair p q⟩, ContinuousMap.ext fun t => by
      change p + q - (p + (t : ℝ) • (q - p)) = q + (t : ℝ) • (p - q)
      rw [← neg_sub p q, smul_neg]
      ring⟩

end Plane

end Published2.MarkedSurface.ArcImageTest
