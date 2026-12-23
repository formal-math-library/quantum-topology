/-
Tests for the diameter of a region of a Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.GeodesicDistance
import Canon.Lemmas.Riemannian.Warped
import Canon.Published3.Riemannian.Diameter

/-!
# Tests for the diameter of a Riemannian manifold

* The distance in the whole manifold is the Riemannian distance, and it is at most the distance in
  an open subset.
* In a convex subset of a Euclidean space the distance is the usual one, and a ball of radius `r`
  has the diameter `2 r`.
* The distance in the slit plane of two points on the two sides of the slit is at least one, however
  close to each other they are.
* The empty set has the diameter zero, and a set that is not connected an infinite one.
-/

namespace Published3.Riemannian.DiameterSanity

open scoped Manifold ContDiff ENNReal
open Bundle Set
open _root_.Riemannian (flatMetric)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)} {U V : Set M}
  {x y : M}

/-- The distance in a region is at most the length of a path in it. -/
theorem distanceIn_le {γ : ℝ → M} (h0 : γ 0 = x) (h1 : γ 1 = y) (hU : MapsTo γ (Icc 0 1) U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) :
    distanceIn g U x y ≤
      (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      Manifold.pathELength 𝓘(ℝ, E) γ 0 1) :=
  iInf₂_le_of_le γ ⟨h0, h1⟩ (iInf₂_le_of_le hU hγ le_rfl)

/-- The distance in a region is at least the distance in the manifold. -/
theorem riemannianEDist_le_distanceIn :
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) x y) ≤ distanceIn g U x y := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact le_iInf₂ fun γ h => le_iInf₂ fun _ hγ =>
    Manifold.riemannianEDist_le_pathELength hγ h.1 h.2 zero_le_one

/-- The distance in the whole manifold is the Riemannian distance. -/
theorem distanceIn_univ : distanceIn g univ x y =
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) x y) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine le_antisymm (le_of_forall_gt fun r hr => ?_) riemannianEDist_le_distanceIn
  obtain ⟨γ, h0, h1, hγ, hlt⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  exact (distanceIn_le h0 h1 (mapsTo_univ _ _) hγ).trans_lt hlt

/-- In a larger region the distance is smaller. -/
theorem distanceIn_anti (h : U ⊆ V) : distanceIn g V x y ≤ distanceIn g U x y :=
  le_iInf₂ fun _ hxy => le_iInf₂ fun hU hγ => distanceIn_le hxy.1 hxy.2 (hU.mono_right h) hγ

/-- On a connected component the distance is that of the manifold. -/
theorem distanceIn_connectedComponent {p : M} (hx : x ∈ connectedComponent p) :
    distanceIn g (connectedComponent p) x y =
      (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) x y) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine le_antisymm (le_of_forall_gt fun r hr => ?_) riemannianEDist_le_distanceIn
  obtain ⟨γ, h0, h1, hγ, hlt⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  refine (distanceIn_le h0 h1 (mapsTo_iff_image_subset.2 ?_) hγ).trans_lt hlt
  rw [connectedComponent_eq hx]
  exact (isPreconnected_Icc.image γ hγ.continuousOn).subset_connectedComponent
    ⟨0, left_mem_Icc.2 zero_le_one, h0⟩

/-- The diameter of a connected component is the supremum of the distances of its points. -/
theorem diameter_connectedComponent {p : M} : diameter g (connectedComponent p) =
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ⨆ x ∈ connectedComponent p, ⨆ y ∈ connectedComponent p,
      Manifold.riemannianEDist 𝓘(ℝ, E) x y) :=
  biSup_congr fun _ hx => biSup_congr fun _ _ => distanceIn_connectedComponent hx

/-- The empty set has the diameter zero. -/
theorem diameter_empty : diameter g ∅ = 0 := by simp [diameter]

/-- A set that is not connected has an infinite diameter. -/
theorem diameter_eq_top_of_not_isPreconnected (h : ¬ IsPreconnected U) : diameter g U = ⊤ := by
  by_contra hne
  refine h (isPreconnected_of_forall_pair fun x hx y hy => ?_)
  have hlt : distanceIn g U x y < ⊤ :=
    ((le_iSup₂ (f := fun y (_ : y ∈ U) => distanceIn g U x y) y hy).trans
      (le_iSup₂ (f := fun x (_ : x ∈ U) => ⨆ y ∈ U, distanceIn g U x y) x hx)).trans_lt
      (lt_top_iff_ne_top.2 hne)
  simp only [distanceIn, iInf_lt_iff] at hlt
  obtain ⟨γ, ⟨h0, h1⟩, hU, hγ, -⟩ := hlt
  exact ⟨γ '' Icc 0 1, hU.image_subset, ⟨0, left_mem_Icc.2 zero_le_one, h0⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, h1⟩, isPreconnected_Icc.image γ hγ.continuousOn⟩

end General

section Euclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U : Set F} {x y : F}

/-- In a region of a Euclidean space the distance is at least the usual one. -/
theorem edist_le_distanceIn : edist x y ≤ distanceIn (flatMetric F) U x y :=
  (_root_.Riemannian.riemannianEDist_flatMetric x y).ge.trans riemannianEDist_le_distanceIn

/-- In a convex subset of a Euclidean space the distance is the usual one. -/
theorem distanceIn_of_convex (hU : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U) :
    distanceIn (flatMetric F) U x y = edist x y := by
  refine le_antisymm ?_ edist_le_distanceIn
  let γ := ContinuousAffineMap.lineMap (R := ℝ) x y
  refine (distanceIn_le (γ := γ) (by simp [γ, ContinuousAffineMap.coe_lineMap_eq])
    (by simp [γ, ContinuousAffineMap.coe_lineMap_eq]) (fun t ht => ?_)
    (contMDiffOn_iff_contDiffOn.2 γ.contDiff.contDiffOn)).trans_eq ?_
  · exact hU.segment_subset hx hy (segment_eq_image_lineMap ℝ x y ▸ ⟨t, ht, rfl⟩)
  · rw [← lintegral_fderiv_lineMap_eq_edist (x := x) (y := y)]
    change Manifold.pathELength 𝓘(ℝ, F) γ 0 1 = _
    rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
    rfl

/-- The diameter of a convex subset of a Euclidean space is the usual one. -/
theorem diameter_of_convex (hU : Convex ℝ U) : diameter (flatMetric F) U = Metric.ediam U :=
  biSup_congr fun _ hx => biSup_congr fun _ hy => distanceIn_of_convex hU hx hy

/-- A ball of radius `r` in a Euclidean space has the diameter `2 r`. -/
theorem diameter_ball [Nontrivial F] (p : F) {r : ℝ} (hr : 0 ≤ r) :
    diameter (flatMetric F) (Metric.ball p r) = ENNReal.ofReal (2 * r) := by
  rw [diameter_of_convex (convex_ball p r), ← Metric.diam_ball_eq p hr, Metric.diam,
    ENNReal.ofReal_toReal Metric.isBounded_ball.ediam_ne_top]

/-- In the plane without the negative half-line the distance of two points on the two sides of the
half-line is at least one, since the paths that join them in this region go around its end. -/
theorem one_le_distanceIn_slitPlane {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ distanceIn (flatMetric ℂ) Complex.slitPlane ⟨-1, δ⟩ ⟨-1, -δ⟩ := by
  refine le_iInf₂ fun γ h => le_iInf₂ fun hU hγ => ?_
  obtain ⟨t, ht, him⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (γ t).im = 0 := by
    have hc : ContinuousOn (fun t => (γ t).im) (Icc 0 1) :=
      Complex.continuous_im.comp_continuousOn hγ.continuousOn
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' zero_le_one hc
      (show (0 : ℝ) ∈ Icc (γ 1).im (γ 0).im by
        rw [h.1, h.2]
        exact ⟨neg_nonpos.2 hδ.le, hδ.le⟩)
    exact ⟨t, ht, h0⟩
  have hre : 0 < (γ t).re := (hU ht).resolve_right (not_not.2 him)
  have h1 : (1 : ℝ≥0∞) ≤ edist (γ 0) (γ t) := by
    rw [edist_dist, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_comm, Complex.dist_eq]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [h.1, Complex.sub_re]
    linarith
  refine h1.trans ?_
  rw [← _root_.Riemannian.riemannianEDist_flatMetric]
  let _ : RiemannianBundle (fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨(flatMetric ℂ).toRiemannianMetric⟩
  exact (Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) rfl rfl
    ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)

end Euclidean

end Published3.Riemannian.DiameterSanity
