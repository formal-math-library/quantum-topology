import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Atlas
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.VertexMap
import Canon.Topology.ThreeManifold.Moise.Proofs.Whitehead.Triangulation
import Canon.Lemmas.Manifold.ChartTransport

/-!
# A triangulated 3-manifold has a smooth structure in which the triangulation is of class `C¹`

The smooth structure of the vertex maps of a subdivision has, about each point, a chart in which
the triangulation is on each simplex of the subdivision a smooth function of the affine weights,
with differential injective on the directions of the simplex.

## Main results

* `Manifold3.isRegularOn_of_regularCharts`
* `Manifold3.exists_smoothStructure_isC1Triangulation`
* `Manifold3.isC1Triangulation_comp_diffeomorph`
-/

noncomputable section

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

namespace Manifold3

/-- Values at affinely independent points of a normed space extend to a continuous affine map. -/
theorem exists_continuousAffineMap_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) (P : E → F) :
    ∃ a : E →ᴬ[ℝ] F, ∀ y ∈ t, a y = P y := by
  classical
  set E₀ : Submodule ℝ E := Submodule.span ℝ (t : Set E)
  have hE₀ : FiniteDimensional ℝ E₀ := Module.Finite.span_of_finite ℝ t.finite_toSet
  obtain ⟨R, hR⟩ := Submodule.ClosedComplemented.of_finiteDimensional E₀
  let t₀ : Finset E₀ := t.subtype (· ∈ E₀)
  have hmem : ∀ x : t₀, (x : E₀).1 ∈ t := fun x => Finset.mem_subtype.1 x.2
  let ι : t₀ ↪ t := ⟨fun x => ⟨(x : E₀).1, hmem x⟩,
    fun x x' h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
  have ht₀ : AffineIndependent ℝ ((↑) : t₀ → E₀) :=
    AffineIndependent.of_comp E₀.subtype.toAffineMap (ht.comp_embedding ι)
  obtain ⟨a, ha⟩ := exists_affine_interpolation ht₀ fun y => P y
  refine ⟨a.comp R.toContinuousAffineMap, fun y hy => ?_⟩
  have hyE : y ∈ E₀ := Submodule.subset_span hy
  show a (R y) = P y
  rw [hR ⟨y, hyE⟩, ha _ (Finset.mem_subtype.2 hy)]

/-- On a face the weights are given by an affine map, whose linear part writes each direction of
the face as a combination of its vertices with coefficients adding up to zero. -/
theorem exists_affineWeights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} {t : Finset E} (ht : t ∈ K.faces) :
    ∃ A : E →ᴬ[ℝ] (t → ℝ),
      (∀ y ∈ convexHull ℝ (t : Set E), ∀ u : t, A y u = bary K u y) ∧
      ∀ w ∈ vectorSpan ℝ (t : Set E),
        ∑ u, A.contLinear w u = 0 ∧ ∑ u : t, A.contLinear w u • (u : E) = w := by
  classical
  obtain ⟨A, hA⟩ := exists_continuousAffineMap_eq (K.indep ht)
    (fun y => fun u : t => if (u : E) = y then (1 : ℝ) else 0)
  refine ⟨A, fun y hy u => ?_, fun w hw => ?_⟩
  · obtain ⟨-, -, h2, h3⟩ := bary_spec ht hy
    conv_lhs => rw [← h3, affine_sum_smul A h2]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun z hz => by
      rw [Pi.smul_apply, hA z hz, smul_eq_mul, mul_ite, mul_one, mul_zero], Finset.sum_ite_eq,
      if_pos u.2]
  · rw [vectorSpan_def] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hw
      have hsingle : ∀ z (hz : z ∈ t), A z = Pi.single (⟨z, hz⟩ : t) (1 : ℝ) := fun z hz => by
        rw [hA z hz]
        funext u
        simp [Pi.single_apply, Subtype.ext_iff]
      rw [A.contLinear_map_vsub, hsingle p hp, hsingle q hq]
      simp [vsub_eq_sub, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]
    | zero => simp
    | add v w _ _ hv hw =>
      exact ⟨by simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, hv.1, hw.1, add_zero],
        by simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, hv.2, hw.2]⟩
    | smul c w _ hw =>
      exact ⟨by simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw.1, mul_zero],
        by simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hw.2]⟩

/-- The maximal atlas of a smooth manifold without boundary has changes of charts strictly
differentiable with injective differential. -/
theorem isC1Atlas_maximalAtlas {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    IsC1Atlas (IsManifold.maximalAtlas (𝓡 n) ∞ M) := by
  have hchange : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M,
      ∀ ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∀ p ∈ φ.source, p ∈ ψ.source →
      ContDiffAt ℝ ∞ (ψ ∘ φ.symm) (φ p) := by
    intro φ hφ ψ hψ p hpφ hpψ
    have h := ((mem_groupoid_of_pregroupoid.1
      (IsManifold.compatible_of_mem_maximalAtlas hφ hψ)).1)
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id_eq, id_eq] at h
    exact h.contDiffAt ((φ.symm.trans ψ).open_source.mem_nhds
      ⟨φ.map_source hpφ, show φ.symm (φ p) ∈ ψ.source by rwa [φ.left_inv hpφ]⟩)
  refine ⟨fun φ hφ ψ hψ p hpφ hpψ =>
    ⟨_, (hchange φ hφ ψ hψ p hpφ hpψ).hasStrictFDerivAt (by simp), ?_⟩⟩
  have h1 := ((hchange φ hφ ψ hψ p hpφ hpψ).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hchange ψ hψ φ hφ p hpψ hpφ).differentiableAt (by simp)).hasFDerivAt
  have hid : HasFDerivAt id ((fderiv ℝ (φ ∘ ψ.symm) (ψ p)).comp (fderiv ℝ (ψ ∘ φ.symm) (φ p)))
      (φ p) := by
    refine (HasFDerivAt.comp (f := ψ ∘ φ.symm) (φ p)
      (by rw [comp_apply, φ.left_inv hpφ]; exact h2) h1).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hpφ),
      (φ.continuousAt_symm (φ.map_source hpφ)).preimage_mem_nhds (ψ.open_source.mem_nhds
        ((φ.left_inv hpφ).symm ▸ hpψ))] with y hy hy'
    simp [ψ.left_inv hy', φ.right_inv hy]
  refine LeftInverse.injective (g := fderiv ℝ (φ ∘ ψ.symm) (ψ p)) fun v => ?_
  simpa using congrArg (fun L : _ →L[ℝ] _ => L v) (hid.unique (hasFDerivAt_id _))

/-- On a tetrahedron of a complex with its weights the weights of the images are the affine
weights. -/
theorem Weights.wt_eq_affineWeights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : SimplicialComplex ℝ E} {M : Type*} [TopologicalSpace M] {f : E → M} {W : Weights M E}
    (hWw : ∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x) {t : Finset E} (ht : t ∈ R.faces)
    {A : E →ᴬ[ℝ] (t → ℝ)} (hA : ∀ y ∈ convexHull ℝ (t : Set E), ∀ u : t, A y u = bary R u y)
    {y : E} (hy : y ∈ convexHull ℝ (t : Set E)) :
    W.wt t (f y) = A y ∧ f y ∈ W.closedFace t := by
  have hyR := R.convexHull_subset_space ht hy
  refine ⟨funext fun u => (hWw u y hyR).trans (hA y hy u).symm, fun u hu => ?_⟩
  by_contra hut
  have := W.mem_carrier.1 hu
  rw [hWw u y hyR, (bary_spec ht hy).2.1 u hut] at this
  exact lt_irrefl _ this

/-- In a smooth structure with regular charts about each point the map of a complex with these
weights is regular on each simplex. -/
theorem isRegularOn_of_regularCharts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : SimplicialComplex ℝ E} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {f : E → M}
    {W : Weights M E} (P : VertexMaps W) (hWf : W.faces = R.faces)
    (hWw : ∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x)
    (hchart : ∀ p, ∃ φ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, p ∈ φ.source ∧ W.IsRegularAt φ p)
    {σ : Finset E} (hσ : σ ∈ R.faces) (hcont : ContinuousOn f (convexHull ℝ (σ : Set E))) :
    IsRegularOn (IsManifold.maximalAtlas (𝓡 3) ∞ M) f σ := by
  classical
  obtain ⟨t, ht', hσt, htc⟩ := P.exists_tetrahedron (hWf.symm ▸ hσ)
  have ht : t ∈ R.faces := hWf ▸ ht'
  obtain ⟨A, hA, hdir⟩ := exists_affineWeights ht
  intro φ hφ x hx hxφ
  have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.2 hσt) hx
  have hwt := fun y hy => Weights.wt_eq_affineWeights hWw ht hA (y := y) hy
  obtain ⟨χ, hχ, hxχ, hreg⟩ := hchart (f x)
  obtain ⟨G, hGev, hGinj, he⟩ := hreg t ht' htc (hwt x hxt).2
  have hG := hGev.self_of_nhds
  rw [(hwt x hxt).1] at hG hGinj
  have hstrict : StrictWithin (fun y => χ (f y)) ((fderiv ℝ G (A x)).comp A.contLinear)
      (convexHull ℝ (σ : Set E)) x := by
    have htend : Tendsto f (𝓝[convexHull ℝ (σ : Set E)] x) (𝓝[W.closedFace t] f x) :=
      tendsto_nhdsWithin_iff.2 ⟨hcont x hx, eventually_nhdsWithin_of_forall fun y hy =>
        (hwt y (convexHull_mono (Finset.coe_subset.2 hσt) hy)).2⟩
    refine ((StrictWithin.of_affine A (convexHull ℝ (σ : Set E)) x).comp_strict hx
      (hG.hasStrictFDerivAt (by simp))).congr_of_eqOn
      (Filter.inter_mem (htend.eventually he) self_mem_nhdsWithin) fun y hy => ?_
    rw [show χ (f y) = G (W.wt t (f y)) from hy.1,
      (hwt y (convexHull_mono (Finset.coe_subset.2 hσt) hy.2)).1]
  refine IsC1Complex.strict_of_one (isC1Atlas_maximalAtlas (n := 3)) hx (hcont x hx)
    (IsManifold.subset_maximalAtlas hχ) hxχ hstrict (fun w hw h0 => ?_) φ hφ hxφ
  obtain ⟨h1, h2⟩ := hdir w (vectorSpan_mono ℝ (Finset.coe_subset.2 hσt) hw)
  rw [← h2, hGinj _ h1 h0]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : E → M}

/-- A triangulated 3-manifold has a smooth structure in whose charts the triangulation is of
class `C¹`. -/
theorem exists_smoothStructure_isC1Triangulation (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := cs
      IsManifold (𝓡 3) ∞ M ∧ IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K f := by
  classical
  obtain ⟨R, W, P, -, hR, hWf, hWw, -⟩ := exists_vertexMaps hbij hcont hfin fun p =>
    exists_halfSpace_chart_of_mem_manifoldInterior
      (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M) ▸ mem_univ p)
  obtain ⟨cs, hcs, -, hchart⟩ := P.exists_smoothStructure fun _ => 1
  let := cs
  refine ⟨cs, hcs, hbij, hcont, hfin, fun s hs =>
    ⟨{σ ∈ R.faces | convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)}, hR.2.2 s hs,
      fun x hx => ?_, fun σ hσ => ⟨(subset_convexHull ℝ _).trans hσ.2, ?_⟩⟩⟩
  · obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R (hR.1.symm ▸ K.convexHull_subset_space hs hx)
    obtain ⟨r, hr, hσr⟩ := hR.2.1 σ hσ
    exact mem_iUnion₂.2 ⟨σ, ⟨hσ, convexHull_subset_of_openFace_mem hr hs
      ((subset_convexHull ℝ _).trans hσr) hxσ hx⟩, openFace_subset_convexHull σ hxσ⟩
  obtain ⟨hσ, hσs⟩ := hσ
  exact isRegularOn_of_regularCharts P hWf hWw
    (fun p => (hchart p).imp fun φ h => ⟨h.1, h.2.1, h.2.2.1⟩) hσ ((hcont s hs).mono hσs)

omit [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] in
/-- A diffeomorphism carries a triangulation of class `C¹` to one. -/
theorem isC1Triangulation_comp_diffeomorph [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (h : IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K f) (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ N) K (Ψ ∘ f) := by
  refine ⟨Ψ.toHomeomorph.bijective.bijOn_univ.comp h.bijOn,
    fun s hs => Ψ.continuous.comp_continuousOn (h.continuousOn s hs), fun C hC => ?_,
    fun s hs => ?_⟩
  · refine (h.finite_meet (Ψ.toHomeomorph ⁻¹' C) (Ψ.toHomeomorph.isCompact_preimage.2 hC)).subset
      ?_
    rintro s ⟨hs, _, ⟨x, hx, rfl⟩, hxC⟩
    exact ⟨hs, f x, mem_image_of_mem f hx, hxC⟩
  obtain ⟨S, hS, hcov, hreg⟩ := h.regular s hs
  refine ⟨S, hS, hcov, fun v hv => ⟨(hreg v hv).1, fun φ hφ x hx hxφ => ?_⟩⟩
  obtain ⟨A, hA, hinj⟩ := (hreg v hv).2 _
    (Manifold.chartMap_mem_maximalAtlas Ψ.symm le_rfl hφ) x hx
    (by simpa [Manifold.chartMap_source] using ⟨_, hxφ, Ψ.symm_apply_apply (f x)⟩)
  exact ⟨A, hA.congr_of_eqOn self_mem_nhdsWithin fun y _ => by simp, hinj⟩

end Manifold3
