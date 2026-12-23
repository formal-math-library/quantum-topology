/-
A finite triangulation with regular charts as a complex of class `C¹`.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# A triangulation with regular charts

A finite complex mapped onto a smooth 3-manifold, with a chart regular at every point, is a complex
of class `C¹`. On each face at a vertex a map linear in the weights is affine, and a function
affine on a face whose sign is constant on the open face has a weak sign on the face.

## Main results

* `SpineCalculus.isC1Complex_of_isRegularAt`
* `SpineCalculus.exists_affine_eq_linearMapAt`
* `SpineCalculus.weakSign_of_sign_openFace`
-/

noncomputable section

open Set Filter Topology Geometry Manifold3 Manifold3.Weights Canon
open scoped Manifold ContDiff

namespace SpineCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {R : SimplicialComplex ℝ E} {W : Weights M E} {f : E → M}

/-- An affine function with constant sign on an open face has a weak sign on the face. -/
theorem weakSign_of_sign_openFace {s : Finset E} (hs : s.Nonempty) (a : E →ᴬ[ℝ] ℝ)
    (h : ∀ x ∈ openFace s, ∀ y ∈ openFace s, SignType.sign (a x) = SignType.sign (a y)) :
    (∀ y ∈ convexHull ℝ (s : Set E), 0 ≤ a y) ∨ ∀ y ∈ convexHull ℝ (s : Set E), a y ≤ 0 := by
  classical
  obtain ⟨m, hm⟩ := openFace_nonempty hs
  obtain ⟨v, hv, hv₁, hvm⟩ := hm
  have hmem : m ∈ openFace s := ⟨v, hv, hv₁, hvm⟩
  have hseg : ∀ y ∈ convexHull ℝ (s : Set E), ∀ t ∈ Ioc (0 : ℝ) 1,
      SignType.sign ((1 - t) * a y + t * a m) = SignType.sign (a m) := fun y hy t ht => by
    obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hy
    have hz : (1 - t) • ∑ x ∈ s, w x • x + t • m =
        ∑ x ∈ s, ((1 - t) * w x + t * v x) • x := by
      rw [← hvm, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      simp only [add_smul, mul_smul]
    have ha : a ((1 - t) • ∑ x ∈ s, w x • x + t • m) =
        (1 - t) * a (∑ x ∈ s, w x • x) + t * a m :=
      Convex.combo_affine_apply (f := a.toAffineMap) (sub_add_cancel 1 t)
    rw [← ha]
    refine h _ ?_ m hmem
    rw [hz]
    exact ⟨_, fun x hx => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 ht.2) (hw x hx)) (mul_pos ht.1 (hv x hx)),
      by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁, hv₁]; ring, rfl⟩
  have hcross : ∀ y ∈ convexHull ℝ (s : Set E), 0 ≤ a m * a y := fun y hy => by
    by_contra hlt
    rw [not_le] at hlt
    have hne : a m - a y ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 h0] at hlt
      exact absurd hlt (not_lt.2 (mul_self_nonneg _))
    have hden : 0 < (a m - a y) ^ 2 := by positivity
    have ht : -a y / (a m - a y) ∈ Ioc (0 : ℝ) 1 := by
      rw [show -a y / (a m - a y) = (a y * a y - a m * a y) / (a m - a y) ^ 2 by field_simp; ring]
      exact ⟨div_pos (by nlinarith) hden, (div_le_one hden).2 (by nlinarith)⟩
    have hz : (1 - -a y / (a m - a y)) * a y + -a y / (a m - a y) * a m = 0 := by
      field_simp
      ring
    have := hseg y hy _ ht
    rw [hz, sign_zero, eq_comm, sign_eq_zero_iff] at this
    simp [this] at hlt
  rcases lt_trichotomy (a m) 0 with hm0 | hm0 | hm0
  · exact Or.inr fun y hy => by nlinarith [hcross y hy]
  · refine Or.inl fun y hy => le_of_eq ?_
    have := hseg y hy (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hm0, sign_zero, sign_eq_zero_iff] at this
    linarith
  · exact Or.inl fun y hy => by nlinarith [hcross y hy]

/-- On a face at a vertex a map linear in the weights is affine. -/
theorem exists_affine_eq_linearMapAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hWf : W.faces = R.faces) (hWw : ∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x)
    (d : E → F) {u : E} {t : Finset E} (ht : t ∈ R.faces) (hu : u ∈ t) :
    ∃ a : E →ᴬ[ℝ] F, ∀ y ∈ convexHull ℝ (t : Set E), W.linearMapAt d u (f y) = a y := by
  obtain ⟨a, ha⟩ := exists_continuousAffineMap_eq (R.indep ht) d
  refine ⟨a, fun y hy => ?_⟩
  have hyR := R.convexHull_subset_space ht hy
  obtain ⟨-, h1, h2, h3⟩ := bary_spec ht hy
  have hcar : W.carrier (f y) ⊆ t := fun v hv => by
    by_contra hvt
    have := W.mem_carrier.1 hv
    rw [hWw v y hyR, h1 v hvt] at this
    exact lt_irrefl _ this
  conv_rhs => rw [← h3, affine_sum_smul a h2]
  rw [linearMapAt_eq d (hWf ▸ ht) hu hcar]
  exact Finset.sum_congr rfl fun v hv => by rw [hWw v y hyR, ha v hv]

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] in
/-- A finite complex mapped bijectively onto a manifold whose smooth structure has a chart regular
at each point is of class `C¹`. -/
theorem isC1Complex_of_isRegularAt (P : VertexMaps W) (hR : R.faces.Finite)
    (hbij : BijOn f R.space univ) (hcont : ContinuousOn f R.space) (hWf : W.faces = R.faces)
    (hWw : ∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x)
    (hchart : ∀ p, ∃ χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ χ.source ∧ W.IsRegularAt χ p) :
    IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R f := by
  refine ⟨hR, hbij.injOn, hcont, fun φ hφ σ hσ x hx hxφ => ?_⟩
  obtain ⟨t, ht, hσt, htc⟩ := P.exists_tetrahedron (hWf.symm ▸ hσ)
  have htR : t ∈ R.faces := hWf ▸ ht
  obtain ⟨A, hA, hdir⟩ := exists_affineWeights htR
  have hsub : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hσt)
  have hwt : ∀ y ∈ convexHull ℝ (t : Set E),
      W.wt t (f y) = A y ∧ f y ∈ W.closedFace t := fun y hy => by
    have hyR := R.convexHull_subset_space htR hy
    refine ⟨funext fun v => (hWw v y hyR).trans (hA y hy v).symm, fun v hv => ?_⟩
    by_contra hvt
    exact ((hWw v y hyR).trans ((bary_spec htR hy).2.1 v hvt)).not_gt (W.mem_carrier.1 hv)
  have hc : ContinuousWithinAt f (convexHull ℝ (σ : Set E)) x :=
    (hcont x (R.convexHull_subset_space hσ hx)).mono (R.convexHull_subset_space hσ)
  obtain ⟨χ, hχ, hxχ, hreg⟩ := hchart (f x)
  obtain ⟨G, hG, hinj, he⟩ := hreg t ht htc (hwt x (hsub hx)).2
  have hG₁ := hG.self_of_nhds
  rw [(hwt x (hsub hx)).1] at hG₁ hinj
  have htend : Tendsto f (𝓝[convexHull ℝ (σ : Set E)] x) (𝓝[W.closedFace t] f x) :=
    tendsto_nhdsWithin_iff.2 ⟨hc, eventually_nhdsWithin_of_forall fun y hy => (hwt y (hsub hy)).2⟩
  have hstrict := ((StrictWithin.of_affine A (convexHull ℝ (σ : Set E)) x).comp_strict hx
    (hG₁.hasStrictFDerivAt (by simp))).congr_of_eqOn (v := fun y => χ (f y))
      (inter_mem (htend.eventually he) self_mem_nhdsWithin) fun y hy => by
        show χ (f y) = G (A y)
        rw [show χ (f y) = G (W.wt t (f y)) from hy.1, (hwt y (hsub hy.2)).1]
  refine IsC1Complex.strict_of_one isC1Atlas_maximalAtlas hx hc hχ hxχ hstrict
    (fun w hw h0 => ?_) φ hφ hxφ
  obtain ⟨h1, h2⟩ := hdir w (vectorSpan_mono ℝ (Finset.coe_subset.2 hσt) hw)
  rw [← h2, hinj _ h1 h0]
  simp

end SpineCalculus

end
