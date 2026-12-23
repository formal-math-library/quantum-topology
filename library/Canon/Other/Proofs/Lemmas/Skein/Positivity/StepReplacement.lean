import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyWindows
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SegmentReplacement
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# One step in the invariance of the signed class

Let two diagrams have curves near continuous curves and common germs at the ends of the arcs. A
short segment of one curve of both is replaced, inside a window, by perturbations of one path: the
same perturbation is applied to both, so that the new curves agree wherever the old ones did and on
the middle of the segment, where they follow any prescribed nearby curve. By `DiscInvariant`,
proved as `discInvariant`, the signed class does not change when a diagram changes inside a window
only.
-/

noncomputable section

open MeasureTheory Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A distance that induces the topology of the carrier; any would do. -/
abbrev carrierMetricSpace (S : MarkedSurface) : MetricSpace S.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  TopologicalSpace.metrizableSpaceMetric S.carrier

attribute [local instance] carrierMetricSpace

/-- A free point is in the range of a planar window. -/
lemma exists_window_mem_range {x : S.carrier} (hx : x ∈ S.freePoints) :
    ∃ φ, IsPlanarWindow S φ ∧ x ∈ range φ := by
  set e := extChartAt (𝓡∂ 2) x
  have hF : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => e x + q.2 :=
    contDiff_const.add contDiff_snd
  obtain ⟨ε, hε, δ, hδ, -, hw⟩ := exists_windowFamily (U := univ) hx.1 hx.2 (s₀ := 0)
    (F := fun q => e x + q.2) (.of_forall fun q => hF.contDiffAt) (by simp [e])
    (fun w hw => by simpa [fderiv_const_add, fderiv_snd] using hw) univ_mem
  obtain ⟨σ, hσ, -, hwin⟩ := hw (δ / 2) (half_pos hδ) (by linarith)
  refine ⟨_, (hwin 0 (mem_ball_self hε)).1, 0, ?_⟩
  have h0 : squeeze (δ / 2) (σ 0) = 0 := by
    ext m
    rcases hσ with rfl | rfl <;> fin_cases m <;> simp [squeeze, swapPlane]
  show e.symm (e x + squeeze (δ / 2) (σ 0)) = x
  rw [h0, add_zero, e.left_inv (mem_extChartAt_source x)]

/-- A function continuous at the points of a compact set is uniformly continuous near it. -/
lemma exists_forall_dist_lt {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] {K : Set α}
    (hK : IsCompact K) {f : α → β} (hf : ∀ x ∈ K, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → dist (f y) (f x) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity hε))
  exact ⟨δ, hδ, fun x hx y hy => by
    rw [dist_comm]; exact h (a := x) (b := y) (by rwa [dist_comm]) hx⟩

/-- A function smooth on an open set around an interval agrees there with a smooth one. -/
lemma exists_contDiff_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set ℝ} (hW : IsOpen W) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ W) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f W) : ∃ q, ContDiff ℝ ∞ q ∧ EqOn q f (Icc a b) := by
  obtain ⟨δ, hδ, hball⟩ := isCompact_Icc.exists_cthickening_subset_open hW hsub
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (a - δ)) / δ) *
    Real.smoothTransition ((b + δ - t) / δ) with hχ
  refine ⟨fun t => χ t • f t, contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => ?_⟩
  · by_cases ht : t ∈ W
    · exact ((Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)).mul (Real.smoothTransition.contDiff.comp
          ((contDiff_const.sub contDiff_id).div_const _))).contDiffAt.smul
            (hf.contDiffAt (hW.mem_nhds ht))
    · have hn : t < a - δ ∨ b + δ < t := by
        by_contra hn
        rw [not_or, not_lt, not_lt] at hn
        refine ht (hball (mem_cthickening_of_dist_le t (max a (min b t)) δ _
          ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩ ?_))
        rw [Real.dist_eq, abs_le]
        rcases le_total t a with h | h
        · rw [max_eq_left ((min_le_right b t).trans h)]
          constructor <;> linarith
        rw [max_eq_right (le_min hab h)]
        rcases le_total t b with h' | h'
        · rw [min_eq_right h']; constructor <;> linarith
        · rw [min_eq_left h']; constructor <;> linarith
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      rcases hn with hn | hn
      · filter_upwards [eventually_lt_nhds hn] with u hu
        simp [hχ, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu.le) hδ.le)]
      · filter_upwards [eventually_gt_nhds hn] with u hu
        simp [hχ, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu.le) hδ.le)]
  · simp only [hχ]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul,
      one_smul] <;> rw [le_div_iff₀ hδ] <;> linarith [ht.1, ht.2]

/-- A convex combination of two vectors near a third one is near it. -/
lemma norm_interpolation_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g x z : E}
    {l r : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hg : ‖g - z‖ < r) (hx : ‖x - z‖ < r) :
    ‖g + l • (x - g) - z‖ < r := by
  rw [show g + l • (x - g) - z = (1 - l) • (g - z) + l • (x - z) by module]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hl.1, Real.norm_of_nonneg (sub_nonneg.2 hl.2)]
  rcases hl.1.eq_or_lt with h | h
  · simp [← h, hg]
  · calc (1 - l) * ‖g - z‖ + l * ‖x - z‖ < (1 - l) * r + l * r :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hg.le (sub_nonneg.2 hl.2))
            (mul_lt_mul_of_pos_left hx h)
      _ = r := by ring

/-- Small perturbations are small along the whole line. -/
lemma eventually_norm_perturbedPath_sub_lt (a b : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ θ in 𝓝 (0 : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      ∀ t, ‖perturbedPath a b q θ t - q t‖ < ε := by
  have h : ∀ᶠ θ in 𝓝 (0 : Fin 3 → EuclideanSpace ℝ (Fin 2)), ∀ t ∈ Icc a b,
      ‖segmentBump a b t • (θ 0 + t • θ 1 + t ^ 2 • θ 2)‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hθ : ∀ k : Fin 3, Continuous fun w : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ => w.1 k :=
      fun k => (continuous_apply k).comp continuous_fst
    refine (Continuous.continuousAt (((contDiff_segmentBump a b).continuous.comp
      continuous_snd).smul (((hθ 0).add (continuous_snd.smul (hθ 1))).add
        ((continuous_snd.pow 2).smul (hθ 2)))).norm).eventually (gt_mem_nhds ?_)
    simpa using hε
  filter_upwards [h] with θ hθ t
  rw [perturbedPath, add_sub_cancel_left]
  by_cases ht : t ∈ Ioo a b
  · exact hθ t (Ioo_subset_Icc_self ht)
  · simpa [segmentBump_eq_zero ht] using hε

namespace CurveDiagram

variable (D : CurveDiagram S) (δ : ℝ)

/-- The parameters at distance at most `δ` from the ends of an arc. -/
def endZone (i : Fin D.numCurves) : Set ℝ :=
  {t | D.isArc i = true ∧ t ∈ Icc (0 : ℝ) 1 ∧ (t ≤ δ ∨ 1 - δ ≤ t)}

/-- Continuous curves of the kinds of those of `D`, free inside, which keep the ends of the arcs. -/
structure IsTarget (c : Fin D.numCurves → ℝ → S.carrier) : Prop where
  continuousOn : ∀ i, ContinuousOn (c i) (paramDomain (D.isArc i))
  periodic : ∀ i, D.isArc i = false → Periodic (c i) 1
  free : ∀ i, ∀ t ∈ innerDomain (D.isArc i), c i t ∈ S.freePoints
  ends : ∀ i, EqOn (c i) (D.curve i) (D.endZone (4 * δ) i)

/-- Curves that form a diagram with signed class `v` and keep the ends of the arcs of `D`. -/
def HasClass (v : ClassicalSkeinAlgebra S) (F : Fin D.numCurves → ℝ → S.carrier) : Prop :=
  ∃ h : IsTransverseMulticurve S D.isArc F,
    (⟨_, _, F, h⟩ : CurveDiagram S).signedClass = v ∧ ∀ i, EqOn (F i) (D.curve i) (D.endZone δ i)

/-- The two families of curves are nearer than `ε` in a given distance. -/
def IsNear (ε : ℝ) (c F : Fin D.numCurves → ℝ → S.carrier) : Prop :=
  ∀ i, ∀ t ∈ paramDomain (D.isArc i), dist (F i t) (c i t) < ε

variable (S) in
/-- The signed class does not change when a diagram changes on one segment inside a disc of a
window only. -/
def DiscInvariant : Prop :=
  ∀ (D : CurveDiagram S) (i : Fin D.numCurves) (c : ℝ → S.carrier)
    (hc : IsTransverseMulticurve S D.isArc (update D.curve i c))
    (φ : EuclideanSpace ℝ (Fin 2) → S.carrier), IsPlanarWindow S φ → ∀ r > (0 : ℝ), ∀ a b : ℝ,
    a < b → b < a + 1 → Icc a b ⊆ innerDomain (D.isArc i) →
    (∀ t, OffPiece (D.isArc i) a b t → c t = D.curve i t) →
    MapsTo (D.curve i) (Icc a b) (φ '' ball 0 r) → MapsTo c (Icc a b) (φ '' ball 0 r) →
    (⟨_, _, update D.curve i c, hc⟩ : CurveDiagram S).signedClass = D.signedClass

variable {D δ} {v : ClassicalSkeinAlgebra S} {F : Fin D.numCurves → ℝ → S.carrier}

lemma HasClass.periodic (h : D.HasClass δ v F) {i : Fin D.numCurves} (hi : D.isArc i = false) :
    Periodic (F i) 1 :=
  h.choose.1 i hi

/-- Shifting a parameter of a periodic curve does not change its value. -/
lemma apply_add_shift {A : Bool} {c : ℝ → S.carrier} (hc : A = false → Periodic c 1) {k : ℤ}
    (hk : IsShift A k) (t : ℝ) : c (t + k) = c t := by
  cases hA : A
  · simpa using (hc hA).int_mul k t
  · simp [hk hA]

/-- Almost every perturbation of a piece inside a window keeps the class. -/
lemma HasClass.ae_replacePiece (hdisc : DiscInvariant S) (h : D.HasClass δ v F)
    (i : Fin D.numCurves) {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} (hφ : IsPlanarWindow S φ)
    {a a' b' b : ℝ} (ha : a < a') (hab : a' < b') (hb' : b' < b) (hb : b < a + 1)
    (hsub : Icc a b ⊆ innerDomain (D.isArc i)) (hF : MapsTo (F i) (Icc a b) (range φ))
    (hend : D.isArc i = true → δ ≤ a' ∧ b' ≤ 1 - δ)
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hq : ContDiff ℝ ∞ q)
    (hold : ∀ t ∈ Icc a b, t ∉ Ioo a' b' → F i t = φ (q t))
    (μ : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, D.HasClass δ v (update F i
      (replacePiece (D.isArc i) a b (F i) fun t => φ (perturbedPath a' b' q θ t))) := by
  obtain ⟨hT, hv, he⟩ := h
  filter_upwards [(⟨_, _, F, hT⟩ : CurveDiagram S).ae_isTransverseMulticurve_replacePiece i
    hφ.coords rfl (by rintro _ ⟨z, rfl⟩; exact hφ.mem_freePoints z) ha hab hb' hb hsub hq hold μ]
    with θ hθ
  set p := perturbedPath a' b' q θ
  have hpq : ∀ t ∈ Icc a b, t ∉ Ioo a' b' → φ (p t) = F i t := fun t ht hn => by
    rw [hold t ht hn, show p t = q t from perturbedPath_of_notMem θ hn]
  have hval : ∀ t ∈ Icc a b,
      replacePiece (D.isArc i) a b (F i) (fun t => φ (p t)) t = φ (p t) := fun t ht =>
    replacePiece_of_mem_Icc hb (hpq a (left_mem_Icc.2 (by linarith)) fun h => by linarith [h.1])
      (hpq b (right_mem_Icc.2 (by linarith)) fun h => by linarith [h.2]) ht
  obtain ⟨r, hr, hrsub⟩ : ∃ r > 0, hφ.coords '' (F i '' Icc a b) ∪ p '' Icc a b ⊆ ball 0 r := by
    have hc : ContinuousOn (F i) (Icc a b) :=
      ((hT.2.1 i).continuousOn).mono fun t ht => innerDomain_subset _ (hsub ht)
    obtain ⟨r, hr⟩ := (((isCompact_Icc.image_of_continuousOn hc).image_of_continuousOn
      (hφ.coords.contMDiffOn_toFun.continuousOn.mono (image_subset_iff.2 hF))).union
        (isCompact_Icc.image (contDiff_perturbedPath_right hq θ).continuous)).isBounded.subset_ball
          0
    exact ⟨max r 1, lt_max_of_lt_right one_pos, hr.trans (ball_subset_ball (le_max_left _ _))⟩
  refine ⟨hθ, (hdisc ⟨_, _, F, hT⟩ i _ hθ φ hφ r hr a b (by linarith) hb hsub
    (fun t ht => replacePiece_of_offPiece ht) (fun t ht => ?_) fun t ht => ?_).trans hv,
    fun j t ht => ?_⟩
  · obtain ⟨z, hz⟩ := hF ht
    exact ⟨z, hrsub (.inl ⟨_, mem_image_of_mem _ ht, by rw [← hz, hφ.coords_apply]⟩), hz⟩
  · exact ⟨p t, hrsub (.inr (mem_image_of_mem _ ht)), (hval t ht).symm⟩
  · by_cases hj : j = i
    · subst hj
      rw [update_self]
      have htz := ht
      obtain ⟨hA, -, hz⟩ := htz
      rcases offPiece_or_exists (D.isArc j) a b t with ho | ⟨k, hk, hm⟩
      · rw [replacePiece_of_offPiece ho]; exact he j ht
      · have hk0 : (k : ℝ) = 0 := by exact_mod_cast hk hA
        rw [hk0, add_zero] at hm
        rw [hval t (Ioo_subset_Icc_self hm), hpq t (Ioo_subset_Icc_self hm) fun h' => by
          rcases hz with hz | hz <;> linarith [hend hA, h'.1, h'.2]]
        exact he j ht
    · rw [update_of_ne hj]; exact he j ht

/-- A smooth path of coordinates near a target, equal to it at the ends of an arc. -/
lemma IsTarget.exists_smooth_near {c : Fin D.numCurves → ℝ → S.carrier} (hc : D.IsTarget δ c)
    (hδ : 0 < δ) (i : Fin D.numCurves) {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : IsPlanarWindow S φ) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ innerDomain (D.isArc i)) (hmaps : MapsTo (c i) (Icc a b) (range φ))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ g ∧
      (∀ t ∈ Icc a b, ‖g t - hφ.coords (c i t)‖ < σ) ∧
      ∀ t ∈ Icc a b, t ∈ D.endZone δ i → g t = hφ.coords (D.curve i t) := by
  have hcont : ContinuousOn (hφ.coords ∘ c i) (Icc a b) :=
    hφ.coords.contMDiffOn_toFun.continuousOn.comp
      ((hc.continuousOn i).mono fun t ht => innerDomain_subset _ (hsub ht)) hmaps
  obtain ⟨g₁, hg₁, hg₁d, -⟩ := ((hcont.domRestrict).Icc_extend' (h := hab)).exists_contDiff_approx
    (⊤ : ℕ∞) (continuous_const (y := σ)) fun _ => hσ
  have hg₁n : ∀ t ∈ Icc a b, ‖g₁ t - hφ.coords (c i t)‖ < σ := fun t ht => by
    have h := hg₁d t
    rwa [IccExtend_of_mem _ _ ht, dist_eq_norm] at h
  cases hA : D.isArc i
  · exact ⟨g₁, hg₁, hg₁n, fun t _ ht => absurd ht.1 (by simp [hA])⟩
  set μ : ℝ → ℝ := fun t =>
    1 - Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition ((1 - δ - t) / δ) with hμdef
  have hμ : ContDiff ℝ ∞ μ := contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))
  have hμ01 : ∀ t, μ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)),
      sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _))⟩
  have hμ0 : ∀ t ∈ Ioo (2 * δ) (1 - 2 * δ), μ t = 0 := fun t ht => by
    simp only [hμdef]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul,
      sub_self] <;> rw [le_div_iff₀ hδ] <;> linarith [ht.1, ht.2]
  -- where the fixed curve is used
  set W := innerDomain (D.isArc i) ∩ D.curve i ⁻¹' range φ
  have hW : IsOpen W := ((D.isTransverse.2.1 i).continuousOn.mono
    (innerDomain_subset _)).isOpen_inter_preimage (isOpen_innerDomain _) hφ.coords.open_source
  have hin : Icc a b ⊆ Ioo 0 1 := by rw [hA] at hsub; exact hsub
  have hzone : ∀ t ∈ Icc a b, t ∉ W → t ∈ Ioo (2 * δ) (1 - 2 * δ) := fun t ht htW => by
    by_contra hn
    refine htW ⟨hsub ht, ?_⟩
    show D.curve i t ∈ range φ
    rw [← hc.ends i ⟨hA, Ioo_subset_Icc_self (hin ht), ?_⟩]
    · exact hmaps ht
    · rcases not_and_or.1 hn with h | h
      · exact .inl (by linarith [not_lt.1 h])
      · exact .inr (by linarith [not_lt.1 h])
  have hD : ContDiffOn ℝ ∞ (fun t => hφ.coords (D.curve i t)) W :=
    contMDiffOn_iff_contDiffOn.1 (hφ.coords.contMDiffOn_toFun.comp
      ((D.isTransverse.2.1 i).mono fun t ht => innerDomain_subset _ ht.1) fun t ht => ht.2)
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    g₁ t + μ t • (hφ.coords (D.curve i t) - g₁ t)
  have hf : ContDiffOn ℝ ∞ f (W ∪ Ioo (2 * δ) (1 - 2 * δ)) := fun t ht => by
    rcases ht with ht | ht
    · exact ((hg₁.contDiffAt).add (hμ.contDiffAt.smul
        ((hD.contDiffAt (hW.mem_nhds ht)).sub hg₁.contDiffAt))).contDiffWithinAt
    · refine (hg₁.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simp [f, hμ0 u hu]
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eqOn_Icc (hW.union isOpen_Ioo) hab
    (fun t ht => (em (t ∈ W)).imp_right (hzone t ht)) hf
  refine ⟨g, hg, fun t ht => ?_, fun t ht htz => ?_⟩
  · rw [hgf ht]
    by_cases hm : t ∈ Ioo (2 * δ) (1 - 2 * δ)
    · simp only [f, hμ0 t hm, zero_smul, add_zero]; exact hg₁n t ht
    · refine norm_interpolation_sub_lt (hμ01 t) (hg₁n t ht) ?_
      rw [← hc.ends i ⟨hA, Ioo_subset_Icc_self (hin ht), ?_⟩, sub_self, norm_zero]
      · exact hσ
      · rcases not_and_or.1 hm with h | h
        · exact .inl (by linarith [not_lt.1 h])
        · exact .inr (by linarith [not_lt.1 h])
  · obtain ⟨-, -, hz⟩ := htz
    have h1 : μ t = 1 := by
      simp only [hμdef]
      rcases hz with hz | hz
      · rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hδ.le), zero_mul, sub_zero]
      · rw [Real.smoothTransition.zero_of_nonpos (x := (1 - δ - t) / δ)
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hδ.le), mul_zero, sub_zero]
    rw [hgf ht]
    simp [f, h1]

/-- The parameters of a middle segment and of its admissible translates. -/
def pieceSet (i : Fin D.numCurves) (m ι : ℝ) : Set (Fin D.numCurves × ℝ) :=
  {p | p.1 = i ∧ ∃ k : ℤ, IsShift (D.isArc i) k ∧ p.2 + k ∈ Icc m (m + ι)}

/-- On the set `R` the two families agree and are nearer than `η` to `c`. -/
def AgreeNear (η : ℝ) (R : Set (Fin D.numCurves × ℝ))
    (c F₁ F₂ : Fin D.numCurves → ℝ → S.carrier) : Prop :=
  ∀ p ∈ R, p.2 ∈ paramDomain (D.isArc p.1) →
    F₁ p.1 p.2 = F₂ p.1 p.2 ∧ dist (F₁ p.1 p.2) (c p.1 p.2) < η

/-- One step: two diagrams near `c` change inside one window so that they agree and are near a
given nearby target also on a middle segment, keeping their classes. -/
theorem exists_step (hdisc : DiscInvariant S)
    {c : Fin D.numCurves → ℝ → S.carrier} (hc : D.IsTarget δ c) (hδ : 0 < δ)
    (i : Fin D.numCurves) {m ι : ℝ} (hι : 0 < ι) (hι1 : 7 * ι < 1)
    (harc : D.isArc i = true → δ ≤ m ∧ m + ι ≤ 1 - δ ∧ 4 * ι ≤ δ)
    {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} (hφ : IsPlanarWindow S φ)
    (hwin : MapsTo (c i) (Icc (m - 3 * ι) (m + 4 * ι)) (range φ)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ε > 0, ∀ c', D.IsTarget δ c' → D.IsNear ε c c' → ∀ η > 0, ∃ θ > 0,
      ∀ (R : Set (Fin D.numCurves × ℝ)) (v₁ v₂ : ClassicalSkeinAlgebra S)
        (F₁ F₂ : Fin D.numCurves → ℝ → S.carrier), D.HasClass δ v₁ F₁ → D.HasClass δ v₂ F₂ →
        D.IsNear ε c F₁ → D.IsNear ε c F₂ → D.AgreeNear θ R c' F₁ F₂ →
        ∃ G₁ G₂, D.HasClass δ v₁ G₁ ∧ D.HasClass δ v₂ G₂ ∧ D.IsNear ε' c G₁ ∧
          D.IsNear ε' c G₂ ∧ D.AgreeNear η (R ∪ D.pieceSet i m ι) c' G₁ G₂ := by
  set a := m - 3 * ι with ha
  set b := m + 4 * ι with hb
  have hsub : Icc a b ⊆ innerDomain (D.isArc i) := by
    cases hA : D.isArc i
    · exact fun t _ => trivial
    · obtain ⟨h1, h2, h3⟩ := harc hA
      exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpar : Icc a b ⊆ paramDomain (D.isArc i) := hsub.trans (innerDomain_subset _)
  set κ := hφ.coords
  have hκsrc : κ.source = range φ := rfl
  have hκc : ∀ x ∈ range φ, ContinuousAt κ x := fun x hx =>
    κ.contMDiffOn_toFun.continuousOn.continuousAt (κ.open_source.mem_nhds hx)
  have hinv : ∀ x ∈ range φ, φ (κ x) = x := fun x hx => κ.left_inv hx
  -- uniform comparisons along a curve in the window
  have hout : ∀ e : ℝ → S.carrier, ContinuousOn e (Icc a b) → MapsTo e (Icc a b) (range φ) →
      ∀ ε₀ > (0 : ℝ), ∃ ρ > 0, ∀ t ∈ Icc a b, ∀ z, ‖z - κ (e t)‖ < ρ → dist (φ z) (e t) < ε₀ := by
    intro e he hm ε₀ hε₀
    obtain ⟨ρ, hρ, h⟩ := exists_forall_dist_lt (isCompact_Icc.image_of_continuousOn
      ((κ.contMDiffOn_toFun.continuousOn.comp he hm : ContinuousOn (κ ∘ e) (Icc a b))))
      (f := φ) (fun x _ => hφ.1.continuous.continuousAt) hε₀
    refine ⟨ρ, hρ, fun t ht z hz => ?_⟩
    have := h _ (mem_image_of_mem _ ht) z (by rwa [dist_eq_norm])
    rwa [Function.comp_apply, hinv _ (hm ht)] at this
  have hinto : ∀ e : ℝ → S.carrier, ContinuousOn e (Icc a b) → MapsTo e (Icc a b) (range φ) →
      ∀ ρ > (0 : ℝ), ∃ ε₀ > 0, ∀ t ∈ Icc a b, ∀ x, dist x (e t) < ε₀ →
        x ∈ range φ ∧ ‖κ x - κ (e t)‖ < ρ := by
    intro e he hm ρ hρ
    have hK := isCompact_Icc.image_of_continuousOn he
    obtain ⟨δ₁, hδ₁, h⟩ := exists_forall_dist_lt hK
      (fun x hx => hκc x (hm.image_subset hx)) hρ
    obtain ⟨δ₂, hδ₂, hth⟩ := hK.exists_thickening_subset_open κ.open_source hm.image_subset
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht x hx => ⟨hth (mem_thickening_iff.2
      ⟨_, mem_image_of_mem _ ht, hx.trans_le (min_le_right _ _)⟩), ?_⟩⟩
    rw [← dist_eq_norm]
    exact h _ (mem_image_of_mem _ ht) x (hx.trans_le (min_le_left _ _))
  have hcc := (hc.continuousOn i).mono hpar
  obtain ⟨ρ₁, hρ₁, hout₁⟩ := hout (c i) hcc hwin ε' hε'
  obtain ⟨ε₀, hε₀, hin₁⟩ := hinto (c i) hcc hwin (ρ₁ / 4) (by linarith)
  refine ⟨min ε₀ ε', lt_min hε₀ hε', fun c' hc' hcc' η hη => ?_⟩
  have hc'm : MapsTo (c' i) (Icc a b) (range φ) := fun t ht =>
    (hin₁ t ht _ ((hcc' i t (hpar ht)).trans_le (min_le_left _ _))).1
  have hc'c := (hc'.continuousOn i).mono hpar
  obtain ⟨ρ₂, hρ₂, hout₂⟩ := hout (c' i) hc'c hc'm η hη
  obtain ⟨θ₀, hθ₀, hin₂⟩ := hinto (c' i) hc'c hc'm (ρ₂ / 2) (half_pos hρ₂)
  refine ⟨min θ₀ η, lt_min hθ₀ hη, fun R v₁ v₂ F₁ F₂ hF₁ hF₂ hn₁ hn₂ hag => ?_⟩
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ : ∃ σ > 0, σ ≤ ρ₁ / 4 ∧ σ ≤ ρ₂ / 2 :=
    ⟨min (ρ₁ / 4) (ρ₂ / 2), lt_min (by linarith) (half_pos hρ₂), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨g, hg, hgn, hgz⟩ := hc'.exists_smooth_near hδ i hφ (by linarith) hsub hc'm hσ
  set bump : ℝ → ℝ := fun t =>
    1 - Real.smoothTransition ((t - (m - ι)) / ι) * Real.smoothTransition ((m + 2 * ι - t) / ι)
    with hbump
  have hbsm : ContDiff ℝ ∞ bump := contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))
  have hb01 : ∀ t, bump t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)),
      sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _))⟩
  have hb0 : ∀ t ∈ Icc m (m + ι), bump t = 0 := fun t ht => by
    simp only [hbump]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul,
      sub_self] <;> rw [le_div_iff₀ hι] <;> linarith [ht.1, ht.2]
  have hb1 : ∀ t, t ≤ m - ι ∨ m + 2 * ι ≤ t → bump t = 1 := fun t ht => by
    simp only [hbump]
    rcases ht with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hι.le), zero_mul, sub_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (m + 2 * ι - t) / ι)
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hι.le), mul_zero, sub_zero]
  -- the interval in which the path is perturbed
  obtain ⟨a', b', ha', hab', hb', hmid, hend, hoff⟩ : ∃ a' b', a < a' ∧ a' < b' ∧ b' < b ∧
      Icc m (m + ι) ⊆ Icc a' b' ∧ (D.isArc i = true → δ ≤ a' ∧ b' ≤ 1 - δ) ∧
      ∀ t ∈ Icc a b, t ∉ Ioo a' b' →
        (t ≤ m - ι ∨ m + 2 * ι ≤ t) ∨ t ∈ D.endZone δ i := by
    cases hA : D.isArc i
    · refine ⟨m - 2 * ι, m + 3 * ι, by linarith, by linarith, by linarith,
        Icc_subset_Icc (by linarith) (by linarith), by simp, fun t _ ht => .inl ?_⟩
      rcases not_and_or.1 ht with h | h
      · exact .inl (by linarith [not_lt.1 h])
      · exact .inr (by linarith [not_lt.1 h])
    · obtain ⟨h1, h2, h3⟩ := harc hA
      rw [hA] at hsub
      refine ⟨max (m - 2 * ι) δ, min (m + 3 * ι) (1 - δ), lt_max_of_lt_left (by linarith),
        (max_le (by linarith) h1).trans_lt ((lt_add_of_pos_right m hι).trans_le
          (le_min (by linarith) h2)), min_lt_of_left_lt (by linarith),
        Icc_subset_Icc (max_le (by linarith) h1) (le_min (by linarith) h2),
        fun _ => ⟨le_max_right _ _, min_le_right _ _⟩, fun t ht htn => ?_⟩
      rcases not_and_or.1 htn with h | h
      · rcases le_max_iff.1 (not_lt.1 h) with h | h
        · exact .inl (.inl (by linarith))
        · exact .inr ⟨hA, Ioo_subset_Icc_self (hsub ht), .inl h⟩
      · rcases min_le_iff.1 (not_lt.1 h) with h | h
        · exact .inl (.inr (by linarith))
        · exact .inr ⟨hA, Ioo_subset_Icc_self (hsub ht), .inr h⟩
  -- the two paths
  have path : ∀ {v : ClassicalSkeinAlgebra S} {F : Fin D.numCurves → ℝ → S.carrier},
      D.HasClass δ v F → D.IsNear (min ε₀ ε') c F →
      MapsTo (F i) (Icc a b) (range φ) ∧ ∃ q, ContDiff ℝ ∞ q ∧
        (∀ t ∈ Icc a b, q t = g t + bump t • (κ (F i t) - g t)) ∧
        ∀ t ∈ Icc a b, t ∉ Ioo a' b' → F i t = φ (q t) := by
    intro v F hF hn
    have hm : MapsTo (F i) (Icc a b) (range φ) := fun t ht =>
      (hin₁ t ht _ ((hn i t (hpar ht)).trans_le (min_le_left _ _))).1
    obtain ⟨hT, -, he⟩ := hF
    set W := innerDomain (D.isArc i) ∩ F i ⁻¹' range φ
    have hW : IsOpen W := ((hT.2.1 i).continuousOn.mono
      (innerDomain_subset _)).isOpen_inter_preimage (isOpen_innerDomain _) κ.open_source
    have hκF : ContDiffOn ℝ ∞ (fun t => κ (F i t)) W :=
      contMDiffOn_iff_contDiffOn.1 (κ.contMDiffOn_toFun.comp
        ((hT.2.1 i).mono fun t ht => innerDomain_subset _ ht.1) fun t ht => ht.2)
    obtain ⟨q, hq, hqe⟩ := exists_contDiff_eqOn_Icc hW (by linarith : a ≤ b)
      (fun t ht => ⟨hsub ht, hm ht⟩)
      (hg.contDiffOn.add (hbsm.contDiffOn.smul (hκF.sub hg.contDiffOn)))
    refine ⟨hm, q, hq, fun t ht => hqe ht, fun t ht htn => ?_⟩
    rw [hqe ht]
    show F i t = φ (g t + bump t • (κ (F i t) - g t))
    rcases hoff t ht htn with h | h
    · simp [hb1 t h, hinv _ (hm ht)]
    · rw [hgz t ht h, ← he i h, sub_self, smul_zero, add_zero, hinv _ (hm ht)]
  obtain ⟨hm₁, q₁, hq₁, hqv₁, hold₁⟩ := path hF₁ hn₁
  obtain ⟨hm₂, q₂, hq₂, hqv₂, hold₂⟩ := path hF₂ hn₂
  set μ : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2)) := Measure.addHaar
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1
    ((eventually_norm_perturbedPath_sub_lt a' b' q₁ hσ).and
      (eventually_norm_perturbedPath_sub_lt a' b' q₂ hσ))
  obtain ⟨ϑ, hϑV, hG₁, hG₂⟩ : ∃ ϑ ∈ V,
      D.HasClass δ v₁ (update F₁ i (replacePiece (D.isArc i) a b (F₁ i)
        fun t => φ (perturbedPath a' b' q₁ ϑ t))) ∧
      D.HasClass δ v₂ (update F₂ i (replacePiece (D.isArc i) a b (F₂ i)
        fun t => φ (perturbedPath a' b' q₂ ϑ t))) := by
    have hae := (hF₁.ae_replacePiece hdisc i hφ ha' hab' hb' (by linarith) hsub hm₁ hend hq₁
      hold₁ μ).and (hF₂.ae_replacePiece hdisc i hφ ha' hab' hb' (by linarith) hsub hm₂ hend hq₂
      hold₂ μ)
    by_contra hne
    exact (hVo.measure_pos μ ⟨0, h0V⟩).ne'
      (measure_mono_null (fun ϑ hϑ h => hne ⟨ϑ, hϑ, h⟩) (ae_iff.1 hae))
  obtain ⟨hpq₁, hpq₂⟩ := hV ϑ hϑV
  set p₁ := perturbedPath a' b' q₁ ϑ
  set p₂ := perturbedPath a' b' q₂ ϑ
  have near : ∀ {F : Fin D.numCurves → ℝ → S.carrier} {q p : ℝ → EuclideanSpace ℝ (Fin 2)},
      D.IsNear (min ε₀ ε') c F → (∀ t ∈ Icc a b, q t = g t + bump t • (κ (F i t) - g t)) →
      (∀ t, ‖p t - q t‖ < σ) →
      D.IsNear ε' c (update F i (replacePiece (D.isArc i) a b (F i) fun t => φ (p t))) := by
    intro F q p hn hqv hp j t ht
    by_cases hj : j = i
    swap
    · rw [update_of_ne hj]; exact (hn j t ht).trans_le (min_le_right _ _)
    subst hj
    rw [update_self]
    rcases offPiece_or_exists (D.isArc j) a b t with ho | ⟨k, hk, hk'⟩
    · rw [replacePiece_of_offPiece ho]; exact (hn j t ht).trans_le (min_le_right _ _)
    rw [replacePiece_of_mem (by linarith) hk hk', ← apply_add_shift (hc.periodic j) hk t]
    have hI := Ioo_subset_Icc_self hk'
    refine hout₁ _ hI _ ((norm_sub_le_norm_sub_add_norm_sub _ (q (t + k)) _).trans_lt ?_)
    have e1 : ‖q (t + k) - κ (c j (t + k))‖ < ρ₁ / 2 := by
      rw [hqv _ hI]
      refine norm_interpolation_sub_lt (hb01 _) ?_ ?_
      · refine (norm_sub_le_norm_sub_add_norm_sub _ (κ (c' j (t + k))) _).trans_lt ?_
        have h1 := hgn _ hI
        have h2 := (hin₁ _ hI _ ((hcc' j _ (hpar hI)).trans_le (min_le_left _ _))).2
        linarith
      · have h2 := (hin₁ _ hI _ ((hn j _ (hpar hI)).trans_le (min_le_left _ _))).2
        linarith
    linarith [hp (t + k)]
  refine ⟨_, _, hG₁, hG₂, near hn₁ hqv₁ hpq₁, near hn₂ hqv₂ hpq₂, fun x hx hxd => ?_⟩
  obtain ⟨j, t⟩ := x
  by_cases hj : j = i
  swap
  · rcases hx with hx | hx
    · simp only [update_of_ne hj]
      exact (hag _ hx hxd).imp_right fun h => h.trans_le (min_le_right _ _)
    · exact absurd hx.1 hj
  subst hj
  simp only [update_self]
  rcases offPiece_or_exists (D.isArc j) a b t with ho | ⟨k, hk, hk'⟩
  · rcases hx with hx | ⟨-, l, hl, hlm⟩
    · rw [replacePiece_of_offPiece ho, replacePiece_of_offPiece ho]
      exact (hag _ hx hxd).imp_right fun h => h.trans_le (min_le_right _ _)
    · exact absurd (⟨by linarith [hlm.1], by linarith [hlm.2]⟩ : t + l ∈ Ioo a b) (ho l hl)
  rw [replacePiece_of_mem (by linarith) hk hk', replacePiece_of_mem (by linarith) hk hk',
    ← apply_add_shift (hc'.periodic j) hk t]
  have hI := Ioo_subset_Icc_self hk'
  obtain ⟨hqq, hnear⟩ : q₁ (t + k) = q₂ (t + k) ∧ ‖q₁ (t + k) - κ (c' j (t + k))‖ < ρ₂ / 2 := by
    rw [hqv₁ _ hI, hqv₂ _ hI]
    rcases hx with hx | ⟨-, l, hl, hlm⟩
    · obtain ⟨he, hd⟩ := hag _ hx hxd
      rw [← apply_add_shift (fun hA => hF₁.periodic hA) hk t,
        ← apply_add_shift (fun hA => hF₂.periodic hA) hk t] at he
      rw [← apply_add_shift (fun hA => hF₁.periodic hA) hk t,
        ← apply_add_shift (hc'.periodic j) hk t] at hd
      refine ⟨by rw [show F₁ j (t + k) = F₂ j (t + k) from he],
        norm_interpolation_sub_lt (hb01 _) ((hgn _ hI).trans_le hσ₂)
          (hin₂ _ hI _ (hd.trans_le (min_le_left _ _))).2⟩
    · obtain rfl : k = l := shift_unique (by linarith) hk'
        (⟨by linarith [hlm.1], by linarith [hlm.2]⟩ : t + l ∈ Ioo a b)
      simp only [hb0 _ hlm, zero_smul, add_zero]
      exact ⟨trivial, (hgn _ hI).trans_le hσ₂⟩
  refine ⟨congrArg φ ?_, hout₂ _ hI _ ?_⟩
  · simp only [p₁, p₂, perturbedPath, hqq]
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (q₁ (t + k)) _).trans_lt
      (by linarith [hpq₁ (t + k)])

end CurveDiagram

end Canon.MarkedSurface

end
