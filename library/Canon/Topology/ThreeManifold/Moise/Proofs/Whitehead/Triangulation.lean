import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Lemmas.SimplicialComplex.LinearImage
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Triangulations of class `C¹` by complexes that may be infinite

A complex in any normed space, mapped bijectively onto a space with charts, so that every compact
set meets the images of finitely many faces and every face is cut into finitely many simplices
along which the map is regular.  Finitely many faces of such a triangulation lie in a subspace of
finite dimension, where they make up a finite complex of class `C¹`; a displacement of that finite
complex supported away from the other faces gives again a triangulation of class `C¹`.

## Main definitions

* `Canon.IsRegularOn`: regularity of a map on one simplex.
* `Canon.IsC1Triangulation`: a triangulation of class `C¹`.

## Main results

* `Canon.IsC1Triangulation.exists_localModel`
* `Canon.IsC1Triangulation.of_localModel`
-/

open Set Filter Geometry Metric
open scoped Topology

namespace Canon

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

/-- The map is regular on the simplex of `v` in each chart: strictly differentiable within it,
with differential injective on its directions. -/
def IsRegularOn (𝔄 : Set (OpenPartialHomeomorph M F)) (f : E → M) (v : Finset E) : Prop :=
  ∀ φ ∈ 𝔄, ∀ x ∈ convexHull ℝ (v : Set E), f x ∈ φ.source →
    ∃ A : E →L[ℝ] F, StrictWithin (fun y => φ (f y)) A (convexHull ℝ (v : Set E)) x ∧
      ∀ w ∈ vectorSpan ℝ (v : Set E), A w = 0 → w = 0

namespace IsRegularOn

variable {𝔄 : Set (OpenPartialHomeomorph M F)} {f g : E → M} {u v : Finset E}

/-- A map regular on a simplex is regular on each simplex inside it. -/
theorem mono (h : IsRegularOn 𝔄 f v) (huv : (u : Set E) ⊆ convexHull ℝ (v : Set E)) :
    IsRegularOn 𝔄 f u := fun φ hφ x hx hxφ => by
  have huv' : convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) :=
    convexHull_min huv (convex_convexHull ℝ _)
  obtain ⟨A, hA, hinj⟩ := h φ hφ x (huv' hx) hxφ
  exact ⟨A, hA.mono huv', fun w hw => hinj w
    (vectorSpan_convexHull (v : Set E) ▸ vectorSpan_mono ℝ huv hw)⟩

/-- Regularity on a simplex depends only on the values there. -/
theorem congr (h : IsRegularOn 𝔄 f v) (hgf : EqOn g f (convexHull ℝ (v : Set E))) :
    IsRegularOn 𝔄 g v := fun φ hφ x hx hxφ => by
  obtain ⟨A, hA, hinj⟩ := h φ hφ x hx (hgf hx ▸ hxφ)
  exact ⟨A, hA.congr_of_eqOn self_mem_nhdsWithin fun y hy => by simp only [hgf hy], hinj⟩

/-- A linear map with a left inverse on the simplex carries regularity to its image. -/
theorem image [DecidableEq E'] (h : IsRegularOn 𝔄 f v) (P : E →L[ℝ] E') (Q : E' →L[ℝ] E)
    (hQP : ∀ x ∈ v, Q (P x) = x) : IsRegularOn 𝔄 (f ∘ Q) (v.image P) := by
  have hcoe : ((v.image P : Finset E') : Set E') = (P : E →ₗ[ℝ] E') '' v := by simp
  have hconv : convexHull ℝ ((v.image P : Finset E') : Set E') =
      P '' convexHull ℝ (v : Set E) := by
    rw [hcoe]
    exact ((P : E →ₗ[ℝ] E').image_convexHull _).symm
  have hQP' : EqOn (fun x => Q (P x)) id (convexHull ℝ (v : Set E)) := fun x hx =>
    convexHull_min (fun y hy => hQP y hy)
      (LinearMap.eqLocus ((Q.comp P : E →L[ℝ] E) : E →ₗ[ℝ] E) LinearMap.id).convex hx
  have hspan : vectorSpan ℝ (v : Set E) ≤
      LinearMap.eqLocus ((Q.comp P : E →L[ℝ] E) : E →ₗ[ℝ] E) LinearMap.id := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [LinearMap.mem_eqLocus, hQP a ha, hQP b hb, vsub_eq_sub]
  intro φ hφ x' hx' hxφ
  rw [hconv] at hx'
  obtain ⟨x, hx, rfl⟩ := hx'
  simp only [Function.comp_apply, hQP' hx, id_eq] at hxφ
  obtain ⟨A, hA, hinj⟩ := h φ hφ x hx hxφ
  refine ⟨A.comp Q, StrictWithin.of_approx fun η hη => ?_, fun w hw h0 => ?_⟩
  · obtain ⟨r, hr, happ⟩ := hA.approx (η := η / (‖Q‖ + 1)) (by positivity)
    refine ⟨r / (‖Q‖ + 1), by positivity, ?_⟩
    rintro a ⟨ha, har⟩ b ⟨hb, hbr⟩
    rw [hconv] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    have hdist : ∀ z ∈ convexHull ℝ (v : Set E), P z ∈ ball (P x) (r / (‖Q‖ + 1)) →
        z ∈ ball x r := fun z hz hzr => by
      rw [mem_ball, dist_eq_norm] at hzr ⊢
      have h1 : z - x = Q (P z - P x) := by
        rw [map_sub, show Q (P z) = z from hQP' hz, show Q (P x) = x from hQP' hx]
      rw [h1]
      calc ‖Q (P z - P x)‖ ≤ (‖Q‖ + 1) * ‖P z - P x‖ :=
            (Q.le_opNorm _).trans (by gcongr; linarith)
        _ < (‖Q‖ + 1) * (r / (‖Q‖ + 1)) := mul_lt_mul_of_pos_left hzr (by positivity)
        _ = r := by field_simp
    have hab := happ a ⟨ha, hdist a ha har⟩ b ⟨hb, hdist b hb hbr⟩
    have hQab : Q (P a - P b) = a - b := by
      rw [map_sub, show Q (P a) = a from hQP' ha, show Q (P b) = b from hQP' hb]
    simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, hQab,
      show Q (P a) = a from hQP' ha, show Q (P b) = b from hQP' hb]
    refine hab.trans ?_
    calc η / (‖Q‖ + 1) * ‖a - b‖ ≤ η / (‖Q‖ + 1) * ((‖Q‖ + 1) * ‖P a - P b‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hQab]
          exact (Q.le_opNorm _).trans (by gcongr; linarith)
      _ = η * ‖P a - P b‖ := by field_simp
  · have hw' : w ∈ (vectorSpan ℝ (v : Set E)).map (P : E →ₗ[ℝ] E') := by
      have := AffineMap.map_vectorSpan
        (f := (P : E →ₗ[ℝ] E').toAffineMap) (s := (v : Set E))
      simp only [LinearMap.toAffineMap_linear] at this
      rw [this]
      simpa [hcoe] using hw
    obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.1 hw'
    have hQw : Q (P w₀) = w₀ := LinearMap.mem_eqLocus.1 (hspan hw₀)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe, hQw] at h0
    rw [hinj w₀ hw₀ h0, map_zero]

end IsRegularOn

/-- A triangulation of class `C¹` of a space with charts: a locally finite complex, mapped
bijectively, continuously on each face and so that a compact set meets finitely many faces, each
face being cut into finitely many simplices on which the map is regular. -/
structure IsC1Triangulation (𝔄 : Set (OpenPartialHomeomorph M F)) (K : SimplicialComplex ℝ E)
    (f : E → M) : Prop where
  /-- The map is a bijection of the space of the complex onto the whole space. -/
  bijOn : BijOn f K.space univ
  /-- The map is continuous on each face. -/
  continuousOn : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E))
  /-- A compact set meets the images of finitely many faces. -/
  finite_meet : ∀ C : Set M, IsCompact C →
    {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite
  /-- Each face is covered by finitely many simplices inside it on which the map is regular. -/
  regular : ∀ s ∈ K.faces, ∃ S : Set (Finset E), S.Finite ∧
    convexHull ℝ (s : Set E) ⊆ ⋃ v ∈ S, convexHull ℝ (v : Set E) ∧
    ∀ v ∈ S, (v : Set E) ⊆ convexHull ℝ (s : Set E) ∧ IsRegularOn 𝔄 f v

namespace IsC1Triangulation

variable {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {f : E → M}

/-- Finitely many faces lie in a subspace of finite dimension, where the union of their hulls is
the space of a finite complex of class `C¹`. -/
theorem exists_localModel (hf : IsC1Triangulation 𝔄 K f) {S : Set (Finset E)} (hS : S.Finite)
    (hSK : S ⊆ K.faces) :
    ∃ (E₀ : Submodule ℝ E) (R : E →L[ℝ] E₀) (K₀ : SimplicialComplex ℝ E₀),
      FiniteDimensional ℝ E₀ ∧ (∀ x : E₀, R x = x) ∧ IsC1Complex 𝔄 K₀ (f ∘ Subtype.val) ∧
      (∀ s ∈ S, convexHull ℝ (s : Set E) ⊆ E₀) ∧
      K₀.space = Subtype.val ⁻¹' ⋃ s ∈ S, convexHull ℝ (s : Set E) := by
  classical
  set T : Set (Finset E) := {t ∈ K.faces | ∃ s ∈ S, t ⊆ s}
  have hT : T.Finite := (hS.biUnion fun s _ => s.powerset.finite_toSet).subset
    fun t ⟨_, s, hs, hts⟩ => mem_iUnion₂.2 ⟨s, hs, Finset.mem_powerset.2 hts⟩
  choose P hPfin hPcov hPreg using fun t : T => hf.regular t t.2.1
  have hTfin := hT.to_subtype
  set E₀ : Submodule ℝ E := Submodule.span ℝ (⋃ t ∈ T, (t : Set E))
  have hE₀ : FiniteDimensional ℝ E₀ :=
    Module.Finite.span_of_finite ℝ (hT.biUnion fun t _ => t.finite_toSet)
  obtain ⟨R, hR⟩ := Submodule.ClosedComplemented.of_finiteDimensional E₀
  have hTE : ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ E₀ := fun t ht =>
    convexHull_min (fun x hx => Submodule.subset_span (mem_biUnion ht hx)) E₀.convex
  have hRval : ∀ x ∈ E₀, (R x : E) = x := fun x hx => congrArg Subtype.val (hR ⟨x, hx⟩)
  -- the subcomplex of the faces below the given ones
  let K' : SimplicialComplex ℝ E :=
    { faces := T
      isRelLowerSet_faces := fun t ht => ⟨(K.isRelLowerSet_faces ht.1).1, fun u hut hu =>
        ⟨(K.isRelLowerSet_faces ht.1).2 hut hu, ht.2.imp fun s hs => ⟨hs.1, hut.trans hs.2⟩⟩⟩
      indep := fun ht => K.indep ht.1
      inter_subset_convexHull := fun ht hu => K.inter_subset_convexHull ht.1 hu.1 }
  have hK'E : K'.space ⊆ E₀ := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact hTE t ht hxt
  have hinj : InjOn (R : E →ₗ[ℝ] E₀) K'.space := fun x hx y hy h => by
    have h' := congrArg Subtype.val h
    simpa [hRval x (hK'E hx), hRval y (hK'E hy)] using h'
  set K₁ := K'.imageOfInjOn (R : E →ₗ[ℝ] E₀) hinj with hK₁
  have hK₁fin : K₁.faces.Finite := K'.finite_faces_imageOfInjOn _ hinj hT
  have hK₁sp : K₁.space = Subtype.val ⁻¹' ⋃ s ∈ S, convexHull ℝ (s : Set E) := by
    rw [hK₁, K'.space_imageOfInjOn]
    ext x
    simp only [mem_image, mem_preimage, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, ⟨-, s, hs, hts⟩, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
      refine ⟨s, hs, ?_⟩
      rw [ContinuousLinearMap.coe_coe, hRval y (hK'E hy)]
      exact convexHull_mono (Finset.coe_subset.2 hts) hyt
    · rintro ⟨s, hs, hxs⟩
      exact ⟨x, SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hSK hs, s, hs, subset_rfl⟩, hxs⟩, hR x⟩
  -- a common subdivision of the simplices of regularity
  set P₀ : Set (Finset E₀) := ⋃ t : T, Finset.image R '' P t
  obtain ⟨K₀, hK₀, hsub, -, hK₀P⟩ :=
    exists_subdivision hK₁fin ∅ (finite_iUnion fun t => (hPfin t).image _ : P₀.Finite)
  have hreg : ∀ u ∈ K₀.faces, IsRegularOn 𝔄 (f ∘ Subtype.val) u := by
    intro u hu
    obtain ⟨x, hx⟩ := openFace_nonempty (SimplicialComplex.nonempty_of_mem_faces hu)
    have hx' : x ∈ K₁.space := hsub.space_eq ▸ openFace_subset_space hu hx
    obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx'
    rw [Finset.coe_image, ← LinearMap.image_convexHull] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (hPcov ⟨t, ht⟩ hy)
    obtain ⟨hvt, hvreg⟩ := hPreg ⟨t, ht⟩ v hv
    have hvE : ∀ z ∈ v, (R z : E) = z := fun z hz => hRval z (hTE t ht (hvt hz))
    have hxv : x ∈ convexHull ℝ ((v.image R : Finset E₀) : Set E₀) := by
      have h := mem_image_of_mem (R : E →ₗ[ℝ] E₀) hyv
      rw [LinearMap.image_convexHull, hyx] at h
      simpa using h
    have huv := hK₀P {v.image R}
      (singleton_subset_iff.2 (mem_iUnion.2 ⟨⟨t, ht⟩, v, hv, rfl⟩)) u hu
      (Or.inr ⟨x, hx, by simpa using hxv⟩)
    exact ((hvreg.image R E₀.subtypeL (fun z hz => hvE z hz))).mono fun z hz => by
      have h := huv (subset_convexHull ℝ _ hz)
      simpa only [mem_singleton_iff, iUnion_iUnion_eq_left] using h
  have hsp : K₀.space = Subtype.val ⁻¹' ⋃ s ∈ S, convexHull ℝ (s : Set E) :=
    hsub.space_eq.trans hK₁sp
  have hmaps : MapsTo (Subtype.val : E₀ → E) K₀.space K.space := fun x hx => by
    rw [hsp] at hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    exact K.convexHull_subset_space (hSK hs) hxs
  refine ⟨E₀, R, K₀, hE₀, hR, ⟨hK₀, hf.bijOn.injOn.comp Subtype.val_injective.injOn hmaps, ?_,
    fun φ hφ u hu x hx hxφ => hreg u hu φ hφ x hx hxφ⟩,
    fun s hs => hTE s ⟨hSK hs, s, hs, subset_rfl⟩, hsp⟩
  rw [hsp, preimage_iUnion₂]
  have hlf : LocallyFinite fun s : S =>
      (Subtype.val : E₀ → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E) :=
    have := hS.to_subtype
    locallyFinite_of_finite _
  refine (hlf.continuousOn_iUnion (fun s => ((s : Finset E).finite_toSet.isClosed_convexHull ℝ
    |>.preimage continuous_subtype_val)) fun s => (hf.continuousOn s (hSK s.2)).comp
      continuous_subtype_val.continuousOn (mapsTo_preimage _ _)).mono fun x hx => ?_
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩

/-- A displacement which fixes all points outside an open set, and whose composite with the finite
complex of the faces meeting that set is of class `C¹`, gives a triangulation of class `C¹`. -/
theorem of_localModel (hf : IsC1Triangulation 𝔄 K f) {S : Set (Finset E)}
    {E₀ : Submodule ℝ E} [FiniteDimensional ℝ E₀] {R : E →L[ℝ] E₀} (hR : ∀ x : E₀, R x = x)
    (hSE : ∀ s ∈ S, convexHull ℝ (s : Set E) ⊆ E₀) {K₁ : SimplicialComplex ℝ E₀}
    {Φ : M ≃ₜ M} (hK₁ : IsC1Complex 𝔄 K₁ (Φ ∘ f ∘ Subtype.val))
    (hK₁sp : Subtype.val ⁻¹' (⋃ s ∈ S, convexHull ℝ (s : Set E)) ⊆ K₁.space)
    {O : Set M} (hΦ : ∀ p ∉ O, Φ p = p)
    (hO : ∀ s ∈ K.faces, (f '' convexHull ℝ (s : Set E) ∩ O).Nonempty → s ∈ S) :
    IsC1Triangulation 𝔄 K (Φ ∘ f) := by
  classical
  refine ⟨Φ.bijective.bijOn_univ.comp hf.bijOn,
    fun s hs => Φ.continuous.comp_continuousOn (hf.continuousOn s hs), fun C hC => ?_,
    fun s hs => ?_⟩
  · refine (hf.finite_meet (Φ ⁻¹' C) (Φ.isCompact_preimage.2 hC)).subset ?_
    rintro s ⟨hs, _, ⟨x, hx, rfl⟩, hxC⟩
    exact ⟨hs, f x, mem_image_of_mem f hx, hxC⟩
  by_cases hsS : s ∈ S
  · have hRval : ∀ x ∈ E₀, (R x : E) = x := fun x hx => congrArg Subtype.val (hR ⟨x, hx⟩)
    set v₀ : Finset E₀ := s.image R
    have hv₀ : convexHull ℝ (v₀ : Set E₀) = R '' convexHull ℝ (s : Set E) := by
      rw [Finset.coe_image]
      exact ((R : E →ₗ[ℝ] E₀).image_convexHull _).symm
    obtain ⟨K₂, hK₂, hsub, -, hK₂v⟩ :=
      exists_subdivision hK₁.finite ∅ (finite_singleton v₀)
    have hK₂C := hK₁.of_isSubdivision hK₂ hsub
    refine ⟨Finset.image (E₀.subtype) '' {u ∈ K₂.faces |
      convexHull ℝ (u : Set E₀) ⊆ convexHull ℝ (v₀ : Set E₀)},
      (hK₂.subset fun u hu => hu.1).image _, fun x hx => ?_, ?_⟩
    · have hxE : x ∈ E₀ := hSE s hsS hx
      have hxK : (⟨x, hxE⟩ : E₀) ∈ K₂.space :=
        hsub.space_eq.symm ▸ hK₁sp (mem_iUnion₂.2 ⟨s, hsS, hx⟩)
      obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace K₂ hxK
      have hxv : (⟨x, hxE⟩ : E₀) ∈ convexHull ℝ (v₀ : Set E₀) := by
        rw [hv₀]
        exact ⟨x, hx, hR ⟨x, hxE⟩⟩
      have huv := hK₂v {v₀} subset_rfl u hu (Or.inr ⟨_, hxu, by simpa using hxv⟩)
      simp only [mem_singleton_iff, iUnion_iUnion_eq_left] at huv
      refine mem_iUnion₂.2 ⟨_, ⟨u, ⟨hu, huv⟩, rfl⟩, ?_⟩
      rw [Finset.coe_image, ← E₀.subtype.image_convexHull]
      exact ⟨_, openFace_subset_convexHull u hxu, rfl⟩
    · rintro _ ⟨u, ⟨hu, huv⟩, rfl⟩
      refine ⟨fun z hz => ?_, ?_⟩
      · simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hy' := huv (subset_convexHull ℝ _ hy)
        rw [hv₀] at hy'
        obtain ⟨x, hx, rfl⟩ := hy'
        change (R x : E) ∈ _
        rw [hRval x (hSE s hsS hx)]
        exact hx
      · have hu' : IsRegularOn 𝔄 (Φ ∘ f ∘ Subtype.val) u := fun φ hφ => hK₂C.strict φ hφ u hu
        refine (hu'.image E₀.subtypeL R fun y _ => hR y).congr fun x hx => ?_
        rw [Finset.coe_image, Submodule.coe_subtypeL, ← E₀.subtype.image_convexHull] at hx
        obtain ⟨y, -, rfl⟩ := hx
        simp [hR y]
  · obtain ⟨P, hP, hcov, hreg⟩ := hf.regular s hs
    refine ⟨P, hP, hcov, fun v hv => ⟨(hreg v hv).1, (hreg v hv).2.congr fun x hx => ?_⟩⟩
    exact hΦ _ fun hxO => hsS (hO s hs
      ⟨f x, mem_image_of_mem f (convexHull_min (hreg v hv).1 (convex_convexHull ℝ _) hx), hxO⟩)

end IsC1Triangulation

end Canon
