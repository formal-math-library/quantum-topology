import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CornerRecognition
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CurveGraph
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PolarGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The corner of a monogon

An arc that is the edge of a disc returns to its marked point. In polar coordinates about this
point its two ends are graphs of the angle over the radius; of the sectors between them exactly one
lies in the disc, and stretching its angle onto a half turn gives sector coordinates at the corner.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The preferred chart at `m`, centred there, with values in the complex plane. -/
def cornerCoord (m x : S.carrier) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm (PlaneCoords.chart m (.refl ℝ _) x)

/-- The inverse of the centred chart. -/
def cornerInv (m : S.carrier) (z : ℂ) : S.carrier :=
  (PlaneCoords.chart m (.refl ℝ _)).invFun (Complex.orthonormalBasisOneI.repr z)

/-- The centred height of `m` over the edge of its half plane. -/
def cornerHeight (m : S.carrier) : ℝ := extChartAt (𝓡∂ 2) m m 0

/-- The angle interpolated between two bounds, the half turn going to the interval between. -/
def cornerAngle (a b : ℝ → ℝ) (r φ : ℝ) : ℝ := a r + (φ / Real.pi + 1 / 2) * (b r - a r)

lemma cornerAngle_neg (a b : ℝ → ℝ) (r : ℝ) : cornerAngle a b r (-(Real.pi / 2)) = a r := by
  rw [cornerAngle, show -(Real.pi / 2) / Real.pi + 1 / 2 = 0 by field_simp; ring, zero_mul,
    add_zero]

lemma cornerAngle_pos (a b : ℝ → ℝ) (r : ℝ) : cornerAngle a b r (Real.pi / 2) = b r := by
  rw [cornerAngle, show Real.pi / 2 / Real.pi + 1 / 2 = 1 by field_simp; ring, one_mul]
  ring

lemma repr_apply_zero (z : ℂ) : Complex.orthonormalBasisOneI.repr z 0 = z.re := by
  simp [Complex.orthonormalBasisOneI_repr_apply]

variable {m : S.carrier}

lemma cornerHeight_nonneg (m : S.carrier) : 0 ≤ cornerHeight m :=
  (chartAt (EuclideanHalfSpace 2) m m).2

lemma cornerCoord_self (m : S.carrier) : cornerCoord m m = 0 := by
  rw [cornerCoord, PlaneCoords.chart_self, map_zero]

lemma cornerInv_zero (m : S.carrier) : cornerInv m 0 = m := by
  rw [cornerInv, map_zero]
  exact PlaneCoords.chart_invFun_zero m _

/-- The radii at which the centred chart is a half disc or a disc. -/
def IsChartRadius (m : S.carrier) (R : ℝ) : Prop :=
  0 < R ∧ (0 < cornerHeight m → R < cornerHeight m) ∧ ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.re + cornerHeight m →
    Complex.orthonormalBasisOneI.repr z ∈ (PlaneCoords.chart m (.refl ℝ _)).target

lemma exists_isChartRadius (m : S.carrier) : ∃ R, IsChartRadius m R := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((Complex.orthonormalBasisOneI.repr.continuous.tendsto' 0 0 (map_zero _)).eventually
      (PlaneCoords.eventually_mem_target m (.refl ℝ _)))
  rcases (cornerHeight_nonneg m).eq_or_lt with h | h
  · refine ⟨ε / 2, half_pos hε, fun h' => absurd h' (h ▸ lt_irrefl _), fun z hz hre =>
      hball (by simpa using hz.trans_lt (half_lt_self hε)) ?_⟩
    simpa [repr_apply_zero, cornerHeight] using hre
  · refine ⟨min (ε / 2) (cornerHeight m / 2), lt_min (half_pos hε) (half_pos h),
      fun _ => (min_le_right _ _).trans_lt (half_lt_self h), fun z hz hre =>
      hball (by simpa using (hz.trans (min_le_left _ _)).trans_lt (half_lt_self hε)) ?_⟩
    simpa [repr_apply_zero, cornerHeight] using hre

namespace IsChartRadius

variable {R : ℝ} (hR : IsChartRadius m R)
include hR

lemma mono {r : ℝ} (hr : 0 < r) (h : r ≤ R) : IsChartRadius m r :=
  ⟨hr, fun hc => h.trans_lt (hR.2.1 hc), fun z hz => hR.2.2 z (hz.trans h)⟩

/-- The closed neighbourhood of the centre of radius `r`. -/
lemma isClosed_image {r : ℝ} (h : r ≤ R) :
    IsClosed (cornerInv m '' {z | ‖z‖ ≤ r ∧ 0 ≤ z.re + cornerHeight m}) := by
  refine (IsCompact.image_of_continuousOn ?_ ?_).isClosed
  · exact (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (Complex.continuous_re.add continuous_const)))
      fun z hz => mem_closedBall_zero_iff.2 hz.1
  · exact (PlaneCoords.chart m (.refl ℝ _)).contMDiffOn_invFun.continuousOn.comp
      Complex.orthonormalBasisOneI.repr.continuous.continuousOn
      fun z hz => hR.2.2 z (hz.1.trans h) hz.2

lemma cornerCoord_cornerInv {z : ℂ} (hz : ‖z‖ ≤ R) (h : 0 ≤ z.re + cornerHeight m) :
    cornerCoord m (cornerInv m z) = z :=
  (congrArg Complex.orthonormalBasisOneI.repr.symm
    ((PlaneCoords.chart m (.refl ℝ _)).right_inv (hR.2.2 z hz h))).trans
      (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)

lemma isInteriorPoint_cornerInv {z : ℂ} (hz : ‖z‖ ≤ R) (h : 0 < z.re + cornerHeight m) :
    (𝓡∂ 2).IsInteriorPoint (cornerInv m z) :=
  PlaneCoords.isInteriorPoint_chart_invFun m _ (hR.2.2 z hz h.le)
    (by simpa [repr_apply_zero, cornerHeight] using h)

/-- Over the edge of the half plane lie boundary points. -/
lemma not_isInteriorPoint_cornerInv {z : ℂ} (hz : ‖z‖ ≤ R) (h : z.re + cornerHeight m = 0) :
    ¬(𝓡∂ 2).IsInteriorPoint (cornerInv m z) := by
  intro hint
  have hy := (hR.2.2 z hz h.ge).2
  set y := (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).symm
    (Complex.orthonormalBasisOneI.repr z) + extChartAt (𝓡∂ 2) m m with hy_def
  have hs := (extChartAt (𝓡∂ 2) m).map_target (show y ∈ (extChartAt (𝓡∂ 2) m).target from hy)
  rw [extChartAt_source] at hs
  have h' := ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ m)
    (x := cornerInv m z) hs).1 hint
  change extChartAt (𝓡∂ 2) m ((extChartAt (𝓡∂ 2) m).symm y) ∈
    _root_.interior (extChartAt (𝓡∂ 2) m).target at h'
  rw [PartialEquiv.right_inv _ hy] at h'
  have h'' := interior_mono (extChartAt_target_subset_range (I := 𝓡∂ 2) m) h'
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h''
  have : y 0 = 0 := by simpa [hy_def, repr_apply_zero, cornerHeight] using h
  exact (ne_of_gt (show (0 : ℝ) < y 0 from h'')) this

omit hR in
lemma cornerInv_cornerCoord {x : S.carrier}
    (hx : x ∈ (PlaneCoords.chart m (.refl ℝ _)).source) : cornerInv m (cornerCoord m x) = x := by
  rw [cornerInv, cornerCoord, LinearIsometryEquiv.apply_symm_apply]
  exact (PlaneCoords.chart m (.refl ℝ _)).left_inv hx

omit hR in
lemma le_re_cornerCoord (m x : S.carrier) :
    0 ≤ (cornerCoord m x).re + cornerHeight m := by
  have h : 0 ≤ extChartAt (𝓡∂ 2) m x 0 := (chartAt (EuclideanHalfSpace 2) m x).2
  have he : cornerCoord m x =
      Complex.orthonormalBasisOneI.repr.symm (extChartAt (𝓡∂ 2) m x - extChartAt (𝓡∂ 2) m m) := rfl
  rw [← repr_apply_zero, he, LinearIsometryEquiv.apply_symm_apply]
  simpa [cornerHeight] using h

omit hR in
/-- The closed neighbourhood is one. -/
lemma image_mem_nhds {r : ℝ} (hr : 0 < r) :
    cornerInv m '' {z | ‖z‖ ≤ r ∧ 0 ≤ z.re + cornerHeight m} ∈ 𝓝 m := by
  set κ := PlaneCoords.chart m (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  have hc : ContinuousAt κ m := κ.contMDiffOn_toFun.continuousOn.continuousAt
    (κ.open_source.mem_nhds (PlaneCoords.mem_chart_source m _))
  have ht := hc.preimage_mem_nhds (show closedBall 0 r ∈ 𝓝 (κ m) by
    rw [PlaneCoords.chart_self]; exact closedBall_mem_nhds _ hr)
  filter_upwards [ht, κ.open_source.mem_nhds (PlaneCoords.mem_chart_source m _)] with x hx hxs
  exact ⟨cornerCoord m x, ⟨((Complex.orthonormalBasisOneI.repr.symm.norm_map _).le).trans
      (mem_closedBall_zero_iff.1 hx), le_re_cornerCoord m x⟩,
    cornerInv_cornerCoord hxs⟩

/-- Small closed neighbourhoods miss a given compact set not containing the centre. -/
lemma eventually_disjoint {K : Set S.carrier} (hK : IsCompact K) (hm : m ∉ K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Disjoint (cornerInv m '' {z | ‖z‖ ≤ r ∧ 0 ≤ z.re + cornerHeight m}) K := by
  have hcont : ContinuousWithinAt (cornerInv m) {z | ‖z‖ ≤ R ∧ 0 ≤ z.re + cornerHeight m} 0 :=
    ((PlaneCoords.chart m (.refl ℝ _)).contMDiffOn_invFun.continuousOn.comp
      Complex.orthonormalBasisOneI.repr.continuous.continuousOn fun z hz => hR.2.2 z hz.1 hz.2) 0
      ⟨by simpa using hR.1.le, by simpa using cornerHeight_nonneg m⟩
  have hev : ∀ᶠ z in 𝓝[{z | ‖z‖ ≤ R ∧ 0 ≤ z.re + cornerHeight m}] (0 : ℂ), cornerInv m z ∉ K :=
    hcont.tendsto.eventually (hK.isClosed.isOpen_compl.mem_nhds (by rwa [cornerInv_zero]))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hR.1)] with r hr
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hsub ⟨mem_ball_zero_iff.2 (hz.1.trans_lt (hr.2.trans_le (min_le_left _ _))),
    hz.1.trans (hr.2.le.trans (min_le_right _ _)), hz.2⟩

end IsChartRadius

/-- A continuous real function on the circle takes one value twice. -/
lemma not_injective_circle_real {h : Circle → ℝ} (hh : Continuous h) : ¬Injective h := by
  intro hinj
  have : PreconnectedSpace Circle := Subtype.preconnectedSpace
    (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ) 1)
  set d : Circle → ℝ := fun z => h z - h (Circle.exp Real.pi * z)
  have hd : Continuous d := hh.sub (hh.comp (continuous_const.mul continuous_id))
  have hpp : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hodd : d (Circle.exp Real.pi * 1) = -d 1 := by
    simp only [d, mul_one, hpp]
    ring
  obtain ⟨z, -, hz⟩ : ∃ z ∈ (univ : Set Circle), d z = 0 := by
    rcases le_total 0 (d 1) with h1 | h1
    · exact isPreconnected_univ.intermediate_value (mem_univ (Circle.exp Real.pi * 1))
        (mem_univ 1) hd.continuousOn ⟨by linarith, h1⟩
    · exact isPreconnected_univ.intermediate_value (mem_univ 1)
        (mem_univ (Circle.exp Real.pi * 1)) hd.continuousOn ⟨h1, by linarith⟩
  have hz' := hinj (sub_eq_zero.1 hz)
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1
    (mul_right_cancel (hz'.symm.trans (one_mul z).symm))
  have hk' : (1 : ℝ) = k * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have : (1 : ℤ) = k * 2 := by exact_mod_cast hk'
  omega

namespace CurveDiagram

variable {D : CurveDiagram S} {i : Fin D.numCurves} {f : closedBall (0 : ℂ) 1 → S.carrier}

/-- An arc that is the edge of a disc returns to its marked point, the only one on it. -/
lemma curve_one_eq_curve_zero (hi : D.isArc i = true) (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) :
    D.curve i 1 = D.curve i 0 ∧ D.component i ∩ S.marked = {D.curve i 0} := by
  have hpd : paramDomain (D.isArc i) = Icc 0 1 := by simp [hi, paramDomain]
  have hmarked : ∀ t ∈ Icc (0 : ℝ) 1, D.curve i t ∈ S.marked ↔ t = 0 ∨ t = 1 := fun t ht => by
    rw [D.isTransverse.mem_marked_iff (hpd ▸ ht)]
    constructor
    · rintro ⟨-, b, rfl⟩
      cases b <;> simp [endParam]
    · rintro (rfl | rfl)
      exacts [⟨hi, false, rfl⟩, ⟨hi, true, rfl⟩]
  have h10 : D.curve i 1 = D.curve i 0 := by
    by_contra hne
    have hinner : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → t ≠ 1 → t ∈ innerDomain (D.isArc i) :=
      fun t ht h0 h1 => by
        rw [hi]; exact ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩
    have hinj : InjOn (D.curve i) (Icc 0 1) := fun s hs t ht e => by
      by_cases hs' : D.curve i s ∈ S.marked
      · rcases (hmarked s hs).1 hs' with rfl | rfl <;>
          rcases (hmarked t ht).1 (e ▸ hs') with rfl | rfl
        exacts [rfl, absurd e.symm hne, absurd e hne, rfl]
      · have ht' : D.curve i t ∉ S.marked := e ▸ hs'
        have hsi := hinner s hs (fun h => hs' ((hmarked s hs).2 (.inl h)))
          (fun h => hs' ((hmarked s hs).2 (.inr h)))
        have hti := hinner t ht (fun h => ht' ((hmarked t ht).2 (.inl h)))
          (fun h => ht' ((hmarked t ht).2 (.inr h)))
        obtain ⟨k, hk⟩ := exists_int_of_curve_eq hf hfe hsi hti e
        rw [hi] at hsi hti
        have h1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hsi.1, hti.2]
        have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [hsi.2, hti.1]
        rw [Int.cast_lt] at h1 h2
        obtain rfl : k = 0 := by omega
        simpa using hk.symm
    have hc : Continuous ((Icc (0 : ℝ) 1).domRestrict (D.curve i)) :=
      (hpd ▸ D.isTransverse.continuousOn i).domRestrict
    set e := (hc.isClosedEmbedding (injOn_iff_injective.1 hinj)).isEmbedding.toHomeomorph
    have hr : ∀ u : Circle, f (circleEdge u) ∈ range ((Icc (0 : ℝ) 1).domRestrict (D.curve i)) :=
      fun u => by
        rw [range_domRestrict, ← hpd]
        exact hfe.subset (mem_image_of_mem f (Circle.norm_coe u))
    refine not_injective_circle_real (h := fun u => (e.symm ⟨f (circleEdge u), hr u⟩ : ℝ))
      (continuous_subtype_val.comp (e.symm.continuous.comp
        ((hf.continuous.comp isEmbedding_circleEdge.continuous).subtype_mk _))) fun a b hab => ?_
    exact isEmbedding_circleEdge.injective (hf.injective
      (congrArg Subtype.val (e.symm.injective (Subtype.ext hab))))
  refine ⟨h10, eq_singleton_iff_unique_mem.2 ⟨⟨⟨0, hpd ▸ left_mem_Icc.2 zero_le_one, rfl⟩,
    (hmarked 0 (left_mem_Icc.2 zero_le_one)).2 (.inl rfl)⟩, ?_⟩⟩
  rintro _ ⟨⟨t, ht, rfl⟩, hm⟩
  rcases (hmarked t (hpd ▸ ht)).1 hm with rfl | rfl
  exacts [rfl, h10]

/-- Near an end an arc is a polar graph in the centred chart, with the direction into the arc as
the first angle. -/
lemma exists_end_graph {j : Fin D.numCurves} (hj : D.isArc j = true) (b : Bool)
    (hend : D.curve j (endParam b) = m) :
    ∃ l₀ > (0 : ℝ), ∀ l ∈ Ioo 0 l₀, ∃ ρ > (0 : ℝ), ∃ a : ℝ → ℝ, l < 1 / 2 ∧
      ContDiffOn ℝ ∞ a (Icc 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun u => ‖cornerCoord m (D.curve j (bif b then 1 - u else u))‖) (Icc 0 l) ∧
      (∀ r ∈ Icc 0 ρ, ∃ u ∈ Icc 0 l,
        cornerCoord m (D.curve j (bif b then 1 - u else u)) = argPoint r (a r)) ∧
      (∀ u ∈ Icc 0 l, D.curve j (bif b then 1 - u else u) ∈ (PlaneCoords.chart m (.refl ℝ _)).source
          ∧
        cornerCoord m (D.curve j (bif b then 1 - u else u)) =
          argPoint ‖cornerCoord m (D.curve j (bif b then 1 - u else u))‖
            (a ‖cornerCoord m (D.curve j (bif b then 1 - u else u))‖) ∧
        ‖cornerCoord m (D.curve j (bif b then 1 - u else u))‖ ≤ ρ) ∧
      (∀ u ∈ Icc 0 l,
        0 < derivWithin (fun u => ‖cornerCoord m (D.curve j (bif b then 1 - u else u))‖)
          (Icc 0 l) u) ∧
      argPoint ‖Complex.orthonormalBasisOneI.repr.symm (endVelocity S (D.curve j) b)‖ (a 0) =
        Complex.orthonormalBasisOneI.repr.symm (endVelocity S (D.curve j) b) := by
  set κ := PlaneCoords.chart m (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  set J := Complex.orthonormalBasisOneI.repr
  set o : ℝ → ℝ := fun u => bif b then 1 - u else u
  have ho : ContDiff ℝ ∞ o := by cases b <;> simp only [o, Bool.cond_true, Bool.cond_false] <;>
    fun_prop
  have ho0 : o 0 = endParam b := by cases b <;> simp [o, endParam]
  have hcm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve j) (Icc 0 1) := by
    simpa [hj, paramDomain] using D.isTransverse.contMDiffOn j
  have hsrc : ∀ᶠ t in 𝓝[Icc 0 1] (endParam b), D.curve j t ∈ κ.source :=
    (hcm.continuousOn (endParam b) (by cases b <;> simp [endParam])).preimage_mem_nhdsWithin
      (κ.open_source.mem_nhds (hend.symm ▸ PlaneCoords.mem_chart_source m _))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 hsrc
  set l := min δ (1 / 2)
  have hl : 0 < l := lt_min hδ (by norm_num)
  have hoI : ∀ u ∈ Ico 0 l, o u ∈ Icc (0 : ℝ) 1 ∧ D.curve j (o u) ∈ κ.source := fun u hu => by
    have hu2 : u < 1 / 2 := hu.2.trans_le (min_le_right _ _)
    have hI : o u ∈ Icc (0 : ℝ) 1 := by
      cases b <;> simp only [o, Bool.cond_true, Bool.cond_false] <;>
        constructor <;> linarith [hu.1]
    refine ⟨hI, hδsub ⟨?_, hI⟩⟩
    rw [mem_ball, Real.dist_eq]
    have := hu.2.trans_le (min_le_left _ _)
    cases b <;> simp [o, endParam, abs_of_nonneg hu.1] <;> linarith
  set c : ℝ → ℂ := fun u => cornerCoord m (D.curve j (o u))
  have hcs : ContDiffOn ℝ ∞ c (Ico 0 l) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun u => κ (D.curve j (o u))) (Ico 0 l) :=
      κ.contMDiffOn_toFun.comp (hcm.comp ho.contMDiff.contMDiffOn fun u hu => (hoI u hu).1)
        fun u hu => (hoI u hu).2
    exact J.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h1.contDiffOn
  have hc0 : c 0 = 0 := by simp only [c, ho0, hend, cornerCoord_self]
  have hd : HasDerivWithinAt c (J.symm (endVelocity S (D.curve j) b)) (Ico 0 l) 0 := by
    have h := PlaneCoords.hasDerivWithinAt_comp (κ := κ) (a := true)
      (c := D.curve j) (t := endParam b) (by simpa [paramDomain] using hcm)
      (endParam_mem_paramDomain b) (hend.symm ▸ PlaneCoords.mem_chart_source m _)
    rw [hend, PlaneCoords.differential_chart] at h
    have ho' : HasDerivWithinAt o (bif b then (-1 : ℝ) else 1) (Ico 0 l) 0 := by
      cases b <;> simp only [o, Bool.cond_true, Bool.cond_false]
      · exact hasDerivWithinAt_id _ _
      · exact ((hasDerivWithinAt_id (0 : ℝ) _).const_sub 1)
    have hcomp := J.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt 0
      ((ho0 ▸ h).scomp 0 ho' fun u hu => by simpa [paramDomain] using (hoI u hu).1)
    rw [ho0] at hcomp
    exact hcomp
  have hv : derivWithin c (Ico 0 l) 0 = J.symm (endVelocity S (D.curve j) b) :=
    hd.derivWithin (uniqueDiffOn_Ico 0 l 0 ⟨le_rfl, hl⟩)
  have hne : derivWithin c (Ico 0 l) 0 ≠ 0 := by
    rw [hv]
    intro h
    have h' := J.symm.injective (h.trans (map_zero _).symm)
    refine D.isTransverse.2.2.1 j (endParam b) (hj ▸ endParam_mem_paramDomain b) ?_
    rw [hj]
    rw [endVelocity, smul_eq_zero] at h'
    exact h'.resolve_left (by cases b <;> simp)
  obtain ⟨l₀, hl₀, hgraph⟩ := exists_polar_graph hl hcs hc0 hne
  refine ⟨l₀, hl₀, fun l' hl' => ?_⟩
  obtain ⟨ρ, hρ, a, hll, ha, hmono, hns, hρl, hcov, hall, ha0, hpos⟩ := hgraph l' hl'
  refine ⟨ρ, hρ, a, hll.trans_le (min_le_right _ _), ha, hns,
    fun r hr => let ⟨u, hu, h, _⟩ := hcov r hr; ⟨u, hu, h⟩,
    fun u hu => ⟨(hoI u ⟨hu.1, hu.2.trans_lt hll⟩).2, hall u hu,
      hρl ▸ hmono.monotoneOn hu (right_mem_Icc.2 hl'.1.le) hu.2⟩, hpos, ?_⟩
  rw [← hv]
  exact ha0

end CurveDiagram

end Canon.MarkedSurface

end
