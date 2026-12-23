/-
Tests for images of ribbon graphs under embeddings.
-/
import Canon.Published2.GraphsIn.Map
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Tests for `Published2.GraphsIn.map`

The example of an image is the unknot of space, a horizontal circle with vertical framing, under a
shear: the circle becomes an ellipse in a sloping plane, and its framing stays vertical.
-/

namespace Published2.GraphsIn.MapSanity

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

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
  {o'' : Manifold.Orientation I'' M''} {f : M → M'} {g : M' → M''}

variable {T : InManifold C o}

/-- Value. The points of the image are the images of the points. -/
theorem support_map (h : EmbedsNear o o' f T.support) : (map T f h).support = f '' T.support := by
  rw [InManifold.support_eq_carrier, InManifold.support_eq_carrier]
  rfl

/-- Value. The map carries the graph onto its image, and this determines the image. -/
theorem carries_iff_eq_map (h : EmbedsNear o o' f T.support) (T' : InManifold C o') :
    T.Carries f T' ↔ T' = map T f h := by
  constructor
  · exact fun hc => InManifold.ext_figure (Prod.ext hc.1 (InManifold.carries_iff.1 hc).2)
  · rintro rfl
    exact InManifold.carries_iff.2 ⟨rfl, rfl⟩

/-- Value. The image under the identity is the graph itself. -/
theorem map_id (h : EmbedsNear o o id T.support) : map T id h = T :=
  ((carries_iff_eq_map h T).1 (InManifold.carries_iff.2
    ⟨by simp only [mfderiv_id]; exact (image_id _).symm, (image_id _).symm⟩)).symm

/-- Value. The image under a diffeomorphism is the one that the library has. -/
theorem map_diffeomorph (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ)
    (h : EmbedsNear o o' ψ T.support) : map T ψ h = T.mapDiffeomorph ψ hψ :=
  rfl

/-- Value. The image of an image is the image under the composite. -/
theorem map_map (hf : EmbedsNear o o' f T.support) (hg : EmbedsNear o' o'' g (map T f hf).support)
    (hgf : EmbedsNear o o'' (g ∘ f) T.support) : map (map T f hf) g hg = map T (g ∘ f) hgf := by
  have hd : ∀ z ∈ T.strands, z.1 ∈ T.support := fun z hz =>
    InManifold.fst_mem_support_of_mem_strands T hz
  have hg' := hg
  rw [support_map] at hg'
  obtain ⟨V, hV, hKV, hg₁, -⟩ := hg'
  obtain ⟨U, hU, hK, hf₁, -⟩ := hf
  refine InManifold.ext (image_image _ _ _) ?_ (image_image _ _ _)
  refine (image_image _ _ _).trans (image_congr fun z hz => ?_)
  have h1 : MDifferentiableAt I I' f z.1 :=
    (hf₁.contMDiffAt (hU.mem_nhds (hK (hd z hz)))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I' I'' g (f z.1) :=
    (hg₁.contMDiffAt (hV.mem_nhds (hKV (mem_image_of_mem f (hd z hz))))).mdifferentiableAt (by simp)
  rw [mfderiv_comp z.1 h2 h1]
  rfl

/-- Value. The image depends only on the map near the graph. -/
theorem map_congr {f' : M → M'} (h : EmbedsNear o o' f T.support)
    (h' : EmbedsNear o o' f' T.support) (he : ∀ p ∈ T.support, f =ᶠ[𝓝 p] f') :
    map T f h = map T f' h' := by
  refine InManifold.ext_figure (Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_))
  · have hz' := he z.1 (InManifold.fst_mem_support_of_mem_strands T hz)
    exact sigma_tangent_ext hz'.self_of_nhds
      (Prod.ext (by rw [hz'.mfderiv_eq]; rfl) (Prod.ext (by rw [hz'.mfderiv_eq]; rfl) rfl))
  · exact Prod.ext (funext fun q => (he _ (InManifold.range_subset_support_of_mem_coupons T hw
      (mem_range_self q))).self_of_nhds) rfl

/-- A private copy of the differential of the shear `(x, y, t) ↦ (x, y, t + x)`, which is linear. -/
private def shearMap : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

private theorem fderiv_shear (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + p.1)) p = shearMap :=
  shearMap.hasFDerivAt.fderiv

/-- An example. The shear `(x, y, t) ↦ (x, y, t + x)` of space embeds a neighbourhood of every
set. -/
theorem embedsNear_shear (K : Set (ℝ × ℝ × ℝ)) :
    EmbedsNear spaceManifoldOrientation spaceManifoldOrientation
      (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + p.1)) K := by
  refine ⟨univ, isOpen_univ, subset_univ K, shearMap.contDiff.contMDiff.contMDiffOn, ?_,
    fun p _ => ?_⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (by linarith [h.1, h.2.2]))
  · refine preservesAt_space_of_det3_pos ?_
    rw [fderiv_shear]
    simp [det3, shearMap]

/-- An example. The unknot of space, the horizontal circle with vertical framing, colour `X` and
either of its two directions `d`, has an image under the shear.  With the direction `true` the
circle runs through the point `(1/2, 3/4, 1/2)` in the direction `(-1, 0, 0)`, and the image runs
through the point `(1/2, 3/4, 1)` in the direction `(-1, 0, -1)`; with the direction `false` both
run the other way.  The framing of the image is vertical and its colour is `X`. -/
theorem mem_strands_map_shear (X : C) (d : Bool)
    (h : EmbedsNear spaceManifoldOrientation spaceManifoldOrientation
      (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + p.1))
      (spaceGraph (Diagram.roundAnnulus X d)).support) :
    (⟨(1 / 2, 3 / 4, 1), (-outward d, 0, -outward d), (0, 0, 1), X⟩ : Σ x : ℝ × ℝ × ℝ,
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) ∈
      (map (spaceGraph (Diagram.roundAnnulus X d)) (fun p => (p.1, p.2.1, p.2.2 + p.1))
        h).strands := by
  have hpi := Real.pi_pos
  have h4 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have e1 : roundStrand (1 / 4) = (1 / 2, 3 / 4, 1 / 2) := by
    simp only [roundStrand, h4, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have e2 : (2 / Real.pi * outward d) • deriv roundStrand (1 / 4) = (-outward d, 0, 0) := by
    rw [deriv_roundStrand, h4, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    exact Prod.ext (by field_simp) rfl
  have hmem : ((1 / 2, 3 / 4, 1 / 2), (-outward d, 0, 0), (0, 0, 1), X) ∈
      (Diagram.roundAnnulus X d).figure.1 := by
    refine ⟨(0 : Fin 1), 1 / 4, ⟨by norm_num, by norm_num⟩, 2 / Real.pi, by positivity, 1,
      one_pos, 0, ?_⟩
    change _ = (roundStrand (1 / 4), (2 / Real.pi * outward d) • deriv roundStrand (1 / 4),
      (1 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ) + (0 : ℝ) • deriv roundStrand (1 / 4), X)
    rw [e1, e2, one_smul, zero_smul, add_zero]
  have hc : (spaceDrawing (Diagram.roundAnnulus X d)).chart = id := rfl
  refine ⟨_, mem_image_of_mem _ hmem, sigma_tangent_ext ?_ ?_⟩
  · simp only [hc, id_eq]
    norm_num
  · simp only [hc, mfderiv_eq_fderiv, fderiv_shear, fderiv_id]
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (by change (0 : ℝ) + -outward d = _; ring)))
      (Prod.ext (Prod.ext rfl (Prod.ext rfl (by change (1 : ℝ) + 0 = 1; norm_num))) rfl)

/-- The unknot of space lies in the open cube. -/
private theorem support_unknot_subset (X : C) (d : Bool) :
    (spaceGraph (Diagram.roundAnnulus X d)).support ⊆ openCube := by
  rw [InManifold.support_eq_carrier]
  refine (image_id _).trans_subset ((Diagram.roundAnnulus_support X d).trans_subset ?_)
  rintro _ ⟨s, rfl⟩
  exact roundStrand_mem_openCube s

/-- An example. The map of space that is the identity on the open cube and `0` elsewhere embeds a
neighbourhood of the unknot, although it is neither continuous nor injective. -/
theorem embedsNear_indicator (X : C) (d : Bool) :
    EmbedsNear spaceManifoldOrientation spaceManifoldOrientation (openCube.indicator id)
      (spaceGraph (Diagram.roundAnnulus X d)).support := by
  have he : ∀ p ∈ openCube, openCube.indicator id =ᶠ[𝓝 p] id := fun p hp =>
    Filter.eventually_of_mem (isOpen_openCube.mem_nhds hp) fun q hq => indicator_of_mem hq id
  refine ⟨openCube, isOpen_openCube, support_unknot_subset X d, fun p hp => ?_,
    fun p hp q hq h => ?_, fun p hp => ?_⟩
  · exact (contMDiffAt_id.congr_of_eventuallyEq (he p hp)).contMDiffWithinAt
  · rwa [indicator_of_mem hp, indicator_of_mem hq] at h
  · exact (Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq (he p hp).symm

/-- An example. The map that is the identity on the open cube and `0` elsewhere carries the unknot
to the unknot. -/
theorem map_indicator (X : C) (d : Bool)
    (h : EmbedsNear spaceManifoldOrientation spaceManifoldOrientation (openCube.indicator id)
      (spaceGraph (Diagram.roundAnnulus X d)).support) :
    map (spaceGraph (Diagram.roundAnnulus X d)) (openCube.indicator id) h =
      spaceGraph (Diagram.roundAnnulus X d) := by
  have h' : EmbedsNear spaceManifoldOrientation spaceManifoldOrientation id
      (spaceGraph (Diagram.roundAnnulus X d)).support :=
    ⟨univ, isOpen_univ, subset_univ _, contMDiff_id.contMDiffOn, injOn_id _,
      fun p _ => Manifold.Orientation.preservesAt_id _ p⟩
  refine (map_congr h h' fun p hp => ?_).trans (map_id h')
  exact Filter.eventually_of_mem (isOpen_openCube.mem_nhds (support_unknot_subset X d hp))
    fun q hq => indicator_of_mem hq id

end Published2.GraphsIn.MapSanity
