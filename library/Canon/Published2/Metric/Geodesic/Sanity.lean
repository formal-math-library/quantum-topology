/-
Tests for geodesics of metric spaces and Busemann functions.
-/
import Canon.Geometry.Metric.SlimTriangles
import Canon.Lemmas.Links2.Metric.Geodesic
import Canon.Published2.Metric.Geodesic
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests for geodesics of metric spaces and Busemann functions
-/

namespace Published2.Metric.GeodesicSanity

open Filter Set Topology
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Geodesic rays and their Busemann functions -/

/-- A map is an `IsGeodesicRay` exactly when each of its initial pieces is a geodesic. -/
theorem isGeodesicRay_iff_isGeodesic {c : ℝ≥0 → X} :
    IsGeodesicRay c ↔
      ∀ L : ℝ≥0, EMetric.IsGeodesic (fun t => c t.toNNReal) L (c 0) (c L) := by
  constructor
  · refine fun hc L => ⟨L.2, by simp, by simp, fun s hs t ht => ?_⟩
    rw [hc.edist_eq, edist_dist, NNReal.dist_eq, Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1]
  · intro h
    refine fun s t => ?_
    have : edist (c (s : ℝ).toNNReal) (c (t : ℝ).toNNReal) = ENNReal.ofReal |(s : ℝ) - t| :=
      (h (max s t)).2.2.2 s ⟨s.2, le_max_left s t⟩ t ⟨t.2, le_max_right s t⟩
    rwa [← NNReal.dist_eq, ← edist_dist, Real.toNNReal_coe, Real.toNNReal_coe] at this

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a normed space the half-line from `p` in the direction `u` is an `IsGeodesicRay` exactly when
`u` is a unit vector. -/
theorem isGeodesicRay_add_smul_iff (p u : E) :
    IsGeodesicRay (fun t : ℝ≥0 => p + (t : ℝ) • u) ↔ ‖u‖ = 1 := by
  have h (s t : ℝ≥0) : dist (p + (s : ℝ) • u) (p + (t : ℝ) • u) = dist s t * ‖u‖ := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.dist_eq]
  constructor
  · intro hc
    have := hc.dist_eq 1 0
    rwa [h, NNReal.dist_eq, NNReal.coe_one, NNReal.coe_zero, sub_zero, abs_one, one_mul] at this
  · exact fun hu => .of_dist_eq fun s t => by rw [h, hu, mul_one]

end Normed

/-- On its own ray `busemann` decreases at unit speed from the value `0`. -/
theorem busemann_apply {c : ℝ≥0 → X} (hc : IsGeodesicRay c) (s : ℝ≥0) : busemann c (c s) = -s := by
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [hc.dist_eq, dist_comm, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht))]
  ring

/-- The function `busemann` of a geodesic ray is the infimum of distance less time. -/
theorem busemann_eq_iInf {c : ℝ≥0 → X} (hc : IsGeodesicRay c) (x : X) :
    busemann c x = ⨅ t : ℝ≥0, (dist x (c t) - t) :=
  hc.busemann_eq_iInf x

/-- The function `busemann` of a geodesic ray changes at most as fast as the distance. -/
theorem lipschitzWith_busemann {c : ℝ≥0 → X} (hc : IsGeodesicRay c) :
    LipschitzWith 1 (busemann c) :=
  .of_le_add fun x y => le_of_tendsto_of_tendsto' (hc.tendsto_busemann x)
    ((hc.tendsto_busemann y).add_const _) fun t => by linarith [dist_triangle x y (c t)]

open scoped RealInnerProductSpace in
/-- In Euclidean space `busemann` of a half-line is an affine function: minus the coordinate in the
direction of the half-line. -/
theorem busemann_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p u : E}
    (hu : ‖u‖ = 1) (x : E) :
    busemann (fun t : ℝ≥0 => p + (t : ℝ) • u) x = -⟪x - p, u⟫ := by
  set w := x - p
  set b := ⟪w, u⟫
  have hd (t : ℝ≥0) : dist x (p + (t : ℝ) • u) = ‖w - (t : ℝ) • u‖ := by
    rw [dist_eq_norm, sub_add_eq_sub_sub]
  have hsq (t : ℝ) : ‖w - t • u‖ ^ 2 = (t - b) ^ 2 + (‖w‖ ^ 2 - b ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, hu, inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hb : 0 ≤ ‖w‖ ^ 2 - b ^ 2 := by
    have := hsq b
    rw [sub_self, zero_pow two_ne_zero, zero_add] at this
    exact this ▸ sq_nonneg _
  have hsub : Tendsto (fun t : ℝ≥0 => (t : ℝ) - b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine Tendsto.limUnder_eq (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun t : ℝ≥0 => -b + (‖w‖ ^ 2 - b ^ 2) / (t - b)) ?_ ?_ ?_)
  · simpa using (tendsto_const_nhds (x := -b)).add (hsub.const_div_atTop (‖w‖ ^ 2 - b ^ 2))
  · refine .of_forall fun t => ?_
    have := abs_le_of_sq_le_sq' (by linarith [hsq t] : ((t : ℝ) - b) ^ 2 ≤ ‖w - (t : ℝ) • u‖ ^ 2)
      (norm_nonneg _)
    rw [hd]
    linarith [this.2]
  · filter_upwards [hsub.eventually_gt_atTop 0] with t ht
    have hK := div_nonneg hb ht.le
    have hle : ‖w - (t : ℝ) • u‖ ≤ (t - b) + (‖w‖ ^ 2 - b ^ 2) / (t - b) := by
      refine abs_le_of_sq_le_sq' ?_ (add_nonneg ht.le hK) |>.2
      have := mul_div_cancel₀ (‖w‖ ^ 2 - b ^ 2) ht.ne'
      rw [hsq]
      nlinarith [sq_nonneg ((‖w‖ ^ 2 - b ^ 2) / (t - b))]
    rw [hd]
    linarith

/-! ### Geodesic paths -/

/-- A path is an `IsGeodesicPath` exactly when, run through at unit speed, it is a geodesic. -/
theorem isGeodesicPath_iff_isGeodesic {x y : X} (h : 0 < dist x y) (γ : Path x y) :
    IsGeodesicPath γ ↔
      EMetric.IsGeodesic (fun t => γ.extend (t / dist x y)) (dist x y) x y := by
  constructor
  · refine fun hγ => ⟨h.le, by simp, by simp [h.ne'], fun s hs t ht => ?_⟩
    have hmem {s : ℝ} (hs : s ∈ Icc 0 (dist x y)) : s / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 h.le, (div_le_one h).2 hs.2⟩
    show edist (γ.extend _) (γ.extend _) = _
    rw [γ.extend_apply (hmem hs), γ.extend_apply (hmem ht), edist_dist, hγ, Subtype.dist_eq,
      Real.dist_eq, ← sub_div, abs_div, abs_of_pos h, div_mul_cancel₀ _ h.ne']
  · intro hγ s t
    have hmem (s : unitInterval) : s * dist x y ∈ Icc 0 (dist x y) :=
      ⟨mul_nonneg s.2.1 h.le, mul_le_of_le_one_left h.le s.2.2⟩
    have : edist (γ.extend (s * dist x y / dist x y)) (γ.extend (t * dist x y / dist x y)) =
        ENNReal.ofReal |s * dist x y - t * dist x y| := hγ.2.2.2 _ (hmem s) _ (hmem t)
    rw [mul_div_cancel_right₀ _ h.ne', mul_div_cancel_right₀ _ h.ne', γ.extend_extends',
      γ.extend_extends', edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _),
      ← sub_mul, abs_mul, abs_of_pos h] at this
    exact this

/-- A path that is nowhere faster than an `IsGeodesicPath` is one. -/
theorem isGeodesicPath_of_dist_le {x y : X} {γ : Path x y}
    (h : ∀ s t, dist (γ s) (γ t) ≤ dist s t * dist x y) : IsGeodesicPath γ := by
  have key (s t : unitInterval) (hst : s ≤ t) : dist s t * dist x y ≤ dist (γ s) (γ t) := by
    have h0 := h 0 s
    have h1 := h t 1
    rw [γ.source, dist_comm 0, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg s.2.1] at h0
    rw [γ.target, dist_comm t, Subtype.dist_eq, Real.dist_eq, Icc.coe_one,
      abs_of_nonneg (sub_nonneg.2 t.2.2)] at h1
    rw [dist_comm s, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hst))]
    linarith [dist_triangle4 x (γ s) (γ t) y]
  refine fun s t => le_antisymm (h s t) ?_
  rcases le_total s t with hst | hst
  · exact key s t hst
  · rw [dist_comm s, dist_comm (γ s)]
    exact key t s hst

/-- An `IsGeodesicPath` may be run through backwards. -/
theorem isGeodesicPath_symm {x y : X} {γ : Path x y} (hγ : IsGeodesicPath γ) :
    IsGeodesicPath γ.symm := fun s t => by
  refine (hγ (unitInterval.symm s) (unitInterval.symm t)).trans ?_
  rw [dist_comm y x, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, sub_sub_sub_cancel_left, abs_sub_comm]

/-- In every normed space the straight segments are an `IsGeodesicPath`. -/
theorem isGeodesicPath_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    IsGeodesicPath (Path.segment x y) := fun s t => dist_lineMap_lineMap x y (s : ℝ) t

/-- In a strictly convex normed space, for example in Euclidean space, a path is an `IsGeodesicPath`
exactly when it is the straight segment with its affine parametrisation. -/
theorem isGeodesicPath_iff_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {x y : E} (γ : Path x y) :
    IsGeodesicPath γ ↔ ∀ t : unitInterval, γ t = AffineMap.lineMap x y (t : ℝ) := by
  constructor
  · intro hγ t
    have h0 := hγ 0 t
    have h1 := hγ t 1
    rw [γ.source, dist_comm 0 t, Subtype.dist_eq, Real.dist_eq] at h0
    rw [γ.target, dist_comm t 1, Subtype.dist_eq, Real.dist_eq] at h1
    refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
    · simpa [abs_of_nonneg t.2.1] using h0
    · simpa [abs_of_nonneg (sub_nonneg.2 t.2.2)] using h1
  · intro h s t
    rw [h, h, dist_lineMap_lineMap, Subtype.dist_eq]

/-! ### Local geodesics -/

/-- An `IsGeodesicPath` is a local geodesic, whose speed is the distance of its end points. -/
theorem isLocalGeodesicWith_of_isGeodesicPath {x y : X} {γ : Path x y} (hγ : IsGeodesicPath γ) :
    IsLocalGeodesicWith (nndist x y) γ :=
  fun _ => ⟨univ, univ_mem, fun s _ t _ => by rw [hγ, coe_nndist, mul_comm]⟩

/-- A map is an `IsLocalGeodesicWith` speed `1` exactly when it is locally isometric. -/
theorem isLocalGeodesicWith_one_iff {I : Set ℝ} {c : I → X} :
    IsLocalGeodesicWith 1 c ↔ ∀ r, ∃ U ∈ 𝓝 r, Isometry (U.domRestrict c) := by
  refine forall_congr' fun r => exists_congr fun U => and_congr_right fun _ => ?_
  rw [isometry_iff_dist_eq]
  simp only [Subtype.forall, domRestrict_apply, NNReal.coe_one, one_mul]
  rfl

/-- On an interval that is not a point the speed of an `IsLocalGeodesicWith` is unique. -/
theorem eq_of_isLocalGeodesicWith {a b : ℝ} (hab : a < b) {v w : ℝ≥0} {c : Icc a b → X}
    (hv : IsLocalGeodesicWith v c) (hw : IsLocalGeodesicWith w c) : v = w := by
  let r : Icc a b := ⟨a, le_rfl, hab.le⟩
  obtain ⟨U, hU, hv⟩ := hv r
  obtain ⟨V, hV, hw⟩ := hw r
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hV)
  have hpos : 0 < min (ε / 2) (b - a) := lt_min (half_pos hε) (sub_pos.2 hab)
  let s : Icc a b := ⟨a + min (ε / 2) (b - a), by linarith, by
    linarith [min_le_right (ε / 2) (b - a)]⟩
  have hs : dist s r = min (ε / 2) (b - a) := by
    rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]
  have hsU := hball (Metric.mem_ball.2 (hs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))))
  have hrU := hball (Metric.mem_ball_self hε)
  exact NNReal.eq (mul_right_cancel₀ (hs ▸ hpos).ne'
    ((hv s hsU.1 r hrU.1).symm.trans (hw s hsU.2 r hrU.2)))

/-- A map that turns back is not an `IsLocalGeodesicWith` any speed: the absolute value on
`[-1, 1]`. -/
theorem not_isLocalGeodesicWith_abs (v : ℝ≥0) :
    ¬ IsLocalGeodesicWith v fun t : Icc (-1 : ℝ) 1 => |(t : ℝ)| := by
  intro h
  obtain ⟨U, hU, hd⟩ := h ⟨0, by norm_num, zero_le_one⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hpos : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hmem (t : ℝ) (ht : |t| ≤ min (ε / 2) 1) : ∃ h : t ∈ Icc (-1 : ℝ) 1, ⟨t, h⟩ ∈ U := by
    refine ⟨abs_le.1 (ht.trans (min_le_right _ _)), hball (Metric.mem_ball.2 ?_)⟩
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero]
    exact (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  obtain ⟨_, h1⟩ := hmem (min (ε / 2) 1) (abs_of_pos hpos).le
  obtain ⟨_, h2⟩ := hmem (-min (ε / 2) 1) ((abs_neg _).trans (abs_of_pos hpos)).le
  obtain ⟨_, h3⟩ := hmem 0 (abs_zero.trans_le hpos.le)
  have e1 := hd _ h1 _ h2
  have e2 := hd _ h1 _ h3
  simp only [Subtype.dist_eq, Real.dist_eq, abs_neg, sub_self, abs_zero, sub_zero,
    sub_neg_eq_add, abs_of_pos hpos, abs_of_pos (add_pos hpos hpos)] at e1 e2
  linarith

theorem isLocalGeodesicWith_circle {p v : ℝ} (hp : 0 < p) (hv : 0 ≤ v) (I : Set ℝ) :
    IsLocalGeodesicWith ⟨v, hv⟩ fun t : I => ((v * t : ℝ) : AddCircle p) := by
  intro r
  refine ⟨{t | v * dist t r < p / 4}, ?_, fun s hs t ht => ?_⟩
  · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hp)
  · have h : |v * s - v * t| ≤ |p| / 2 := by
      have := mul_le_mul_of_nonneg_left (dist_triangle_right s t r) hv
      rw [← mul_sub, abs_mul, abs_of_nonneg hv, abs_of_pos hp, ← Real.dist_eq, ← Subtype.dist_eq]
      have hs : v * dist s r < p / 4 := hs
      have ht : v * dist t r < p / 4 := ht
      linarith
    rw [dist_eq_norm, ← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff p hp.ne').2 h, ← mul_sub,
      abs_mul, abs_of_nonneg hv, Subtype.dist_eq, Real.dist_eq]
    rfl

/-- A path once or more round a circle is an `IsLocalGeodesicWith` speed `1`, as is every shorter
one, but it is isometric only if it covers at most half of the circle. -/
theorem isometry_circle_iff {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) :
    IsLocalGeodesicWith 1 (fun t : Icc 0 L => ((t : ℝ) : AddCircle p)) ∧
      (Isometry (fun t : Icc 0 L => ((t : ℝ) : AddCircle p)) ↔ L ≤ p / 2) := by
  have h1 := isLocalGeodesicWith_circle hp zero_le_one (Icc 0 L)
  simp only [one_mul] at h1
  refine ⟨h1, fun h => ?_, fun h => .of_dist_eq fun s t => ?_⟩
  · have := h.dist_eq ⟨L, hL, le_rfl⟩ ⟨0, le_rfl, hL⟩
    rw [dist_eq_norm, ← AddCircle.coe_sub, Subtype.dist_eq, Real.dist_eq,
      AddCircle.norm_coe_eq_abs_iff p hp.ne', sub_zero, abs_of_nonneg hL, abs_of_pos hp] at this
    exact this
  · rw [dist_eq_norm, ← AddCircle.coe_sub, Subtype.dist_eq, Real.dist_eq,
      AddCircle.norm_coe_eq_abs_iff p hp.ne', abs_of_pos hp]
    exact (abs_sub_le_of_nonneg_of_le s.2.1 s.2.2 t.2.1 t.2.2).trans h

theorem hasConstantSpeedOnWith_of_dist {f : ℝ → X} {s : Set ℝ} {v : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = v * dist x y) : HasConstantSpeedOnWith f s v := by
  rw [hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  have hlip : LipschitzOnWith v f (s ∩ Icc x y) :=
    .of_dist_le_mul fun a ha b hb => (h a ha.1 b hb.1).le
  rw [ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine le_antisymm ((hlip.comp_eVariationOn_le (mapsTo_id _)).trans ?_) ?_
  · gcongr
    exact ((monotone_id.monotoneOn s).eVariationOn_eq hx hy).le
  · refine le_trans ?_ (eVariationOn.edist_le f ⟨hy, hxy, le_rfl⟩ ⟨hx, le_rfl, hxy⟩)
    rw [edist_dist, h y hy x hx, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy),
      ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- A map that is an `IsLocalGeodesicWith` speed `v` on an interval has speed `v` there in the sense
of Mathlib: the length of each of its pieces is `v` times the time that it takes. -/
theorem hasConstantSpeedOnWith {a b : ℝ} {v : ℝ≥0} {f : ℝ → X}
    (h : IsLocalGeodesicWith v ((Icc a b).domRestrict f)) :
    HasConstantSpeedOnWith f (Icc a b) v := by
  obtain hab | hab := lt_or_ge b a
  · rw [Icc_eq_empty hab.not_ge]
    exact hasConstantSpeedOnWith_of_subsingleton f subsingleton_empty v
  choose U hU hd using h
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun r => interior (U r)) (fun _ => isOpen_interior)
    fun r _ => mem_iUnion.2 ⟨r, mem_interior_iff_mem_nhds.2 (hU r)⟩
  have key (n : ℕ) : HasConstantSpeedOnWith f (Icc a (t n)) v := by
    induction n with
    | zero =>
      rw [ht0, Icc_self]
      exact hasConstantSpeedOnWith_of_subsingleton f subsingleton_singleton v
    | succ n ih =>
      refine ih.Icc_Icc (hasConstantSpeedOnWith_of_dist fun x hx y hy => ?_)
      obtain ⟨r, hr⟩ := hsub n
      have hmem {x : ℝ} (hx : x ∈ Icc (t n : ℝ) (t (n + 1))) :
          (⟨x, (t n).2.1.trans hx.1, hx.2.trans (t (n + 1)).2.2⟩ : Icc a b) ∈ U r :=
        interior_subset (hr ⟨hx.1, hx.2⟩)
      exact hd r _ (hmem hx) _ (hmem hy)
  rw [← hm m le_rfl]
  exact key m

/-! ### The space of local geodesics that issue from a point -/

/-- The constant map is among the `localGeodesicsFrom` its point. -/
theorem const_mem_localGeodesicsFrom (x : X) : .const _ x ∈ localGeodesicsFrom x :=
  ⟨rfl, 0, fun _ => ⟨univ, univ_mem, fun s _ t _ => by
    rw [ContinuousMap.const_apply, ContinuousMap.const_apply, dist_self, NNReal.coe_zero,
      zero_mul]⟩⟩

section StrictConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

theorem exists_eventually_eq {v : ℝ≥0} {c : unitInterval → E} (h : IsLocalGeodesicWith v c)
    (r : unitInterval) : ∃ w : E, ∀ᶠ s in 𝓝 r, c s = c r + ((s : ℝ) - r) • w := by
  obtain ⟨U, hU, hd⟩ := h r
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  let a : unitInterval := ⟨max 0 (r - ε / 2), le_max_left _ _, max_le zero_le_one
    (by linarith [r.2.2])⟩
  let b : unitInterval := ⟨min 1 (r + ε / 2), le_min zero_le_one (by linarith [r.2.1]),
    min_le_left _ _⟩
  have hab : (a : ℝ) < b := by
    refine max_lt (lt_min one_pos ?_) (lt_min ?_ ?_) <;> linarith [r.2.1, r.2.2]
  have hU {s : unitInterval} (has : a ≤ s) (hsb : s ≤ b) : s ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : (r : ℝ) - ε / 2 ≤ s := (le_max_right _ _).trans has
    have h2 : (s : ℝ) ≤ r + ε / 2 := le_trans hsb (min_le_right _ _)
    constructor <;> linarith
  have hline {s : unitInterval} (has : a ≤ s) (hsb : s ≤ b) :
      c s = c a + ((s : ℝ) - a) • ((b - a : ℝ)⁻¹ • (c b - c a)) := by
    have hba : (0 : ℝ) < b - a := sub_pos.2 hab
    have h1 := hd a (hU le_rfl hab.le) s (hU has hsb)
    have h2 := hd s (hU has hsb) b (hU hab.le le_rfl)
    have h3 := hd a (hU le_rfl hab.le) b (hU hab.le le_rfl)
    rw [dist_comm a s, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 has))] at h1
    rw [dist_comm s b, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hsb))] at h2
    rw [dist_comm a b, Subtype.dist_eq, Real.dist_eq, abs_of_pos hba] at h3
    have := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (r := (s - a) / (b - a : ℝ))
      (x := c a) (y := c s) (z := c b) ?_ ?_
    · rw [this, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_smul, add_comm,
        div_eq_mul_inv]
    · rw [h1, h3]
      field_simp
    · rw [h2, h3]
      field_simp
      ring
  have har : a ≤ r := Subtype.coe_le_coe.1 (max_le r.2.1 (by linarith))
  have hrb : r ≤ b := Subtype.coe_le_coe.1 (le_min r.2.2 (by linarith))
  refine ⟨(b - a : ℝ)⁻¹ • (c b - c a), ?_⟩
  filter_upwards [Metric.ball_mem_nhds r (half_pos hε)] with s hs
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
  have has : a ≤ s := Subtype.coe_le_coe.1 (max_le s.2.1 (by linarith [hs.1]))
  have hsb : s ≤ b := Subtype.coe_le_coe.1 (le_min s.2.2 (by linarith [hs.2]))
  rw [hline has hsb, hline har hrb, add_assoc, ← add_smul]
  congr 2
  ring

theorem eq_add_smul_of_isLocalGeodesicWith {v : ℝ≥0} {c : unitInterval → E}
    (h : IsLocalGeodesicWith v c) : ∃ w : E, ∀ t, c t = c 0 + (t : ℝ) • w := by
  choose w hw using exists_eventually_eq h
  have hconst : IsLocallyConstant w := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    filter_upwards [(hw r).eventually_nhds, (hw r)] with s hs hsr
    have := ((hs.and (hw s)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := s) (s := {s}ᶜ))
    obtain ⟨t, ⟨h1, h2⟩, hts⟩ := this.exists
    rw [h1, hsr, add_assoc, add_right_inj, ← sub_eq_iff_eq_add', ← sub_smul,
      sub_sub_sub_cancel_right] at h2
    exact (smul_right_injective E (sub_ne_zero.2 fun h => hts (Subtype.ext h)) h2).symm
  have hconst' : IsLocallyConstant fun s => c s - (s : ℝ) • w 0 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    filter_upwards [hw r] with s hs
    rw [hs, hconst.apply_eq_of_preconnectedSpace r 0, sub_smul]
    abel
  refine ⟨w 0, fun t => ?_⟩
  have := hconst'.apply_eq_of_preconnectedSpace t 0
  rw [Icc.coe_zero, zero_smul, sub_zero, sub_eq_iff_eq_add] at this
  exact this

/-- In a strictly convex normed space the `localGeodesicsFrom` a point are the straight segments
from it: sending each to its end point is an isometry onto the space. -/
theorem exists_isometryEquiv (p : E) :
    ∃ e : localGeodesicsFrom p ≃ᵢ E, ∀ c, e c = c.1 1 := by
  have hline (c : localGeodesicsFrom p) (t : unitInterval) :
      c.1 t = p + (t : ℝ) • (c.1 1 - p) := by
    obtain ⟨w, hw⟩ := eq_add_smul_of_isLocalGeodesicWith c.2.2.choose_spec
    rw [hw t, hw 1, c.2.1, Icc.coe_one, one_smul, add_sub_cancel_left]
  let g (x : E) : localGeodesicsFrom p :=
    ⟨⟨fun t => p + (t : ℝ) • (x - p), by fun_prop⟩, by simp, ‖x - p‖₊, fun _ =>
      ⟨univ, univ_mem, fun s _ t _ => by
        show dist (p + (s : ℝ) • (x - p)) (p + (t : ℝ) • (x - p)) = _
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
        rfl⟩⟩
  refine ⟨.mk' (fun c => c.1 1) g (fun x => ?_) (.of_dist_eq fun c c' => ?_), fun _ => rfl⟩
  · show p + ((1 : unitInterval) : ℝ) • (x - p) = x
    rw [Icc.coe_one, one_smul, add_sub_cancel]
  · refine le_antisymm (ContinuousMap.dist_apply_le_dist 1) ?_
    refine (ContinuousMap.dist_le dist_nonneg).2 fun t => ?_
    rw [hline c, hline c', dist_add_left, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

end StrictConvex

/-- In a circle there is one among the `localGeodesicsFrom` a point that returns to the point and is
not constant; a geodesic cannot do this. -/
theorem exists_localGeodesicsFrom_circle :
    ∃ c : localGeodesicsFrom (0 : UnitAddCircle), c.1 1 = 0 ∧ c.1 ≠ .const _ 0 := by
  refine ⟨⟨⟨fun t => ((1 * t : ℝ) : UnitAddCircle), ?_⟩, ?_, _,
    isLocalGeodesicWith_circle one_pos zero_le_one _⟩, ?_, fun h => ?_⟩
  · exact (AddCircle.continuous_mk' 1).comp (by fun_prop)
  · simp
  · show ((1 * (1 : unitInterval) : ℝ) : UnitAddCircle) = 0
    rw [Icc.coe_one, one_mul]
    exact AddCircle.coe_period 1
  · have h1 : ((1 * (1 / 2) : ℝ) : UnitAddCircle) = 0 :=
      DFunLike.congr_fun h ⟨1 / 2, by norm_num, by norm_num⟩
    have h2 := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero (x := 1 * (1 / 2))).2
      (by norm_num)
    rw [h1, norm_zero] at h2
    norm_num at h2

end Published2.Metric.GeodesicSanity
