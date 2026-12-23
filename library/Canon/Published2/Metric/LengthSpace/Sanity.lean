/-
Tests for length spaces.
-/
import Canon.Geometry.Metric.SlimTriangles
import Canon.Published2.Metric.LengthSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Tests for length spaces
-/

namespace Published2.Metric.LengthSpaceSanity

open Set
open scoped NNReal

variable {X : Type*} [PseudoEMetricSpace X]

theorem edist_le_eVariationOn {x y : X} (γ : Path x y) : edist x y ≤ eVariationOn γ univ := by
  have := eVariationOn.edist_le γ (mem_univ (0 : unitInterval)) (mem_univ 1)
  rwa [γ.source, γ.target] at this

theorem univ_inter_Icc : univ ∩ Icc (0 : unitInterval) 1 = univ :=
  (univ_inter _).trans (eq_univ_of_forall fun t => ⟨t.2.1, t.2.2⟩)

theorem eVariationOn_le_of_lipschitzWith {K : ℝ≥0} {f : unitInterval → X} (hf : LipschitzWith K f) :
    eVariationOn f univ ≤ K := by
  refine ((hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (mapsTo_id _)).trans ?_
  have h := (Subtype.mono_coe (· ∈ Icc (0 : ℝ) 1)).monotoneOn univ |>.eVariationOn_eq
    (mem_univ (0 : unitInterval)) (mem_univ 1)
  have h1 : eVariationOn (id : unitInterval → unitInterval) univ = 1 := by
    rw [univ_inter_Icc] at h
    refine h.trans ?_
    simp
  rw [h1, mul_one]

/-- Every space whose points are joined by geodesics is an `IsLengthSpace`. -/
theorem isLengthSpace_of_isGeodesic
    (h : ∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), EMetric.IsGeodesic γ L x y) : IsLengthSpace X := by
  intro x y
  refine le_antisymm (le_iInf fun γ => edist_le_eVariationOn γ) ?_
  obtain ⟨γ, L, hL, rfl, rfl, hγ⟩ := h x y
  have hmem (t : unitInterval) : t * L ∈ Icc 0 L :=
    ⟨mul_nonneg t.2.1 hL, mul_le_of_le_one_left hL t.2.2⟩
  have hlip : LipschitzWith L.toNNReal fun t : unitInterval => γ (t * L) := fun s t => by
    rw [hγ _ (hmem s) _ (hmem t), ← sub_mul, abs_mul, abs_of_nonneg hL, mul_comm,
      ENNReal.ofReal_mul hL, Subtype.edist_eq, edist_dist, Real.dist_eq]
    rfl
  refine iInf_le_of_le ⟨⟨_, hlip.continuous⟩, by simp, by simp⟩
    ((eVariationOn_le_of_lipschitzWith hlip).trans_eq ?_)
  rw [hγ 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩, zero_sub, abs_neg, abs_of_nonneg hL]
  rfl

/-- A normed space is an `IsLengthSpace`. -/
theorem isLengthSpace_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsLengthSpace E := by
  refine isLengthSpace_of_isGeodesic fun x y => ?_
  obtain rfl | h := eq_or_ne x y
  · refine ⟨fun _ => x, 0, le_rfl, rfl, rfl, fun s hs t ht => ?_⟩
    rw [Icc_self, mem_singleton_iff] at hs ht
    simp [hs, ht]
  · have h := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
    refine ⟨fun t => x + t • (‖y - x‖⁻¹ • (y - x)), ‖y - x‖, h.le, by simp, ?_, fun s _ t _ => ?_⟩
    · show x + ‖y - x‖ • (‖y - x‖⁻¹ • (y - x)) = y
      rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul, add_sub_cancel]
    · rw [edist_dist, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ h.ne', mul_one, Real.norm_eq_abs]

/-- The two axes of the plane, with the distance of the plane `ℝ × ℝ`, are path connected but no
`IsLengthSpace`: a path from `(1, 0)` to `(0, 1)` has length `2` at least, but the distance of these
two points is `1`. -/
theorem not_isLengthSpace_axes : ¬IsLengthSpace {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := by
  intro h
  let a : {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := ⟨(1, 0), .inr rfl⟩
  let b : {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := ⟨(0, 1), .inl rfl⟩
  have hab : edist a b = 1 := by
    rw [edist_dist, Subtype.dist_eq]
    simp [a, b, Prod.dist_eq]
  have hle : 2 ≤ edist a b := by
    rw [h a b]
    refine le_iInf fun γ => ?_
    have hcont : Continuous fun t => (γ t).1.1 - (γ t).1.2 := by fun_prop
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont
      (c := 0) ⟨1, by simp [b]⟩ ⟨0, by simp [a]⟩
    have hzero : (γ t).1 = (0, 0) := by
      have hxy : (γ t).1.1 = (γ t).1.2 := sub_eq_zero.1 ht
      obtain h | h := (γ t).2
      · exact Prod.ext h (hxy ▸ h)
      · exact Prod.ext (hxy.trans h) h
    have h1 := eVariationOn.edist_le γ (s := univ ∩ Icc 0 t) ⟨mem_univ 0, le_rfl, t.2.1⟩
      ⟨mem_univ t, t.2.1, le_rfl⟩
    have h2 := eVariationOn.edist_le γ (s := univ ∩ Icc t 1) ⟨mem_univ t, le_rfl, t.2.2⟩
      ⟨mem_univ 1, t.2.2, le_rfl⟩
    have h3 := eVariationOn.Icc_add_Icc γ (s := univ) (a := 0) (b := t) (c := 1) t.2.1 t.2.2
      (mem_univ t)
    rw [univ_inter_Icc] at h3
    refine le_trans ?_ ((add_le_add h1 h2).trans_eq h3)
    rw [γ.source, γ.target, Subtype.edist_eq, Subtype.edist_eq, hzero]
    simp [a, b, edist_dist, one_add_one_eq_two]
  rw [hab] at hle
  exact absurd hle (by norm_num)

/-! ### A length space in which some distances are not attained -/

theorem eVariationOn_trans_le {x y z : X} (γ : Path x y) (γ' : Path y z) :
    eVariationOn (γ.trans γ') univ ≤ eVariationOn γ univ + eVariationOn γ' univ := by
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rw [← univ_inter_Icc, ← eVariationOn.Icc_add_Icc _ (b := h) h.2.1 h.2.2 (mem_univ h),
    univ_inter_Icc]
  refine add_le_add ?_ ?_
  · refine (eVariationOn.congr fun t ht => ?_).trans_le (eVariationOn.comp_le_of_monotoneOn γ
      (fun t : unitInterval => projIcc 0 1 zero_le_one (2 * t : ℝ)) (fun s _ t _ hst =>
        monotone_projIcc _ (mul_le_mul_of_nonneg_left hst zero_le_two)) (mapsTo_univ _ _))
    rw [← Path.extend_extends', Path.extend_trans_of_le_half _ _ ht.2.2]
    rfl
  · refine (eVariationOn.congr fun t ht => ?_).trans_le (eVariationOn.comp_le_of_monotoneOn γ'
      (fun t : unitInterval => projIcc 0 1 zero_le_one (2 * t - 1 : ℝ)) (fun s _ t _ hst =>
        monotone_projIcc _ (sub_le_sub_right (mul_le_mul_of_nonneg_left
          (Subtype.coe_le_coe.2 hst) zero_le_two) 1)) (mapsTo_univ _ _))
    rw [← Path.extend_extends', Path.extend_trans_of_half_le _ _ ht.2.1]
    rfl

theorem exists_path_of_notMem_segment {x y : {z : ℂ // z ≠ 0}} (h : (0 : ℂ) ∉ segment ℝ (x : ℂ) y) :
    ∃ γ : Path x y, eVariationOn γ univ ≤ edist x y := by
  have hne (t : unitInterval) : AffineMap.lineMap (k := ℝ) (x : ℂ) y (t : ℝ) ≠ 0 := by
    intro ht
    refine h ?_
    rw [segment_eq_image_lineMap]
    exact ⟨t, t.2, ht⟩
  have hlip : LipschitzWith (nndist x y)
      fun t : unitInterval => (⟨_, hne t⟩ : {z : ℂ // z ≠ 0}) := by
    refine .of_dist_le_mul fun s t => ?_
    rw [Subtype.dist_eq, dist_lineMap_lineMap, mul_comm]
    rfl
  refine ⟨⟨⟨_, hlip.continuous⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, ?_⟩
  rw [edist_nndist]
  exact eVariationOn_le_of_lipschitzWith hlip

/-- The plane without the origin is an `IsLengthSpace`. -/
theorem isLengthSpace_punctured : IsLengthSpace {z : ℂ // z ≠ 0} := by
  intro x y
  refine le_antisymm (le_iInf fun γ => edist_le_eVariationOn γ) ?_
  by_cases h : (0 : ℂ) ∉ segment ℝ (x : ℂ) y
  · obtain ⟨γ, hγ⟩ := exists_path_of_notMem_segment h
    exact iInf_le_of_le γ hγ
  -- the segment goes through the origin: make a small detour
  rw [not_not] at h
  have hdist := dist_add_dist_of_mem_segment h
  obtain ⟨a, b, ha, hb, hab, hxy⟩ := h
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_add] at hab
    exact y.2 (by simpa [hab] using hxy)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [add_zero] at hab
    exact x.2 (by simpa [hab] using hxy)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hx : 0 < ‖(x : ℂ)‖ := norm_pos_iff.2 x.2
  set δ : ℝ := ε / (2 * ‖(x : ℂ)‖)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hzero {s t : ℝ} (h : ((s : ℂ) + t * Complex.I) * x = 0) : s = 0 ∧ t = 0 := by
    have h := (mul_eq_zero.1 h).resolve_right x.2
    exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  let z : {z : ℂ // z ≠ 0} := ⟨δ * Complex.I * x, by simp [hδ.ne', x.2]⟩
  obtain ⟨γ, hγ⟩ := exists_path_of_notMem_segment (x := x) (y := z) <| by
    rintro ⟨s, t, -, -, hst, h⟩
    have := hzero (s := s) (t := t * δ) (by
      refine Eq.trans ?_ h
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring)
    rw [this.1, (mul_eq_zero.1 this.2).resolve_right hδ.ne', add_zero] at hst
    exact zero_ne_one hst
  obtain ⟨γ', hγ'⟩ := exists_path_of_notMem_segment (x := z) (y := y) <| by
    rintro ⟨s, t, -, -, hst, h⟩
    have := hzero (s := -(t * a)) (t := s * b * δ) (by
      rw [Complex.real_smul, Complex.real_smul] at h hxy
      push_cast
      linear_combination (b : ℂ) * h - t * hxy)
    rw [neg_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero] at this
    rw [this.1.resolve_right ha0, (this.2.resolve_right hδ.ne').resolve_right hb0, add_zero] at hst
    exact zero_ne_one hst
  refine iInf_le_of_le (γ.trans γ') ((eVariationOn_trans_le γ γ').trans
    ((add_le_add hγ hγ').trans ?_))
  have hz : ‖(z : ℂ)‖ = ε / 2 := by
    simp only [z, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos hδ, δ]
    field_simp
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add dist_nonneg ε.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := dist_triangle (x : ℂ) 0 z
  have h2 := dist_triangle (z : ℂ) 0 y
  rw [dist_zero_left, hz] at h1
  rw [dist_zero_right, hz] at h2
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, ← hdist]
  linarith

/-- In the plane without the origin no path from `1` to `-1` is as short as their distance, the
infimum that `IsLengthSpace` asks for. -/
theorem edist_ne_eVariationOn (γ : Path (⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0}) ⟨-1, by simp⟩) :
    edist (⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0}) ⟨-1, by simp⟩ ≠ eVariationOn γ univ := by
  intro h
  have hcont : Continuous fun t => (γ t).1.re := by fun_prop
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont
    (c := 0) ⟨1, by simp⟩ ⟨0, by simp⟩
  have him : 0 < (γ t).1.im ^ 2 := sq_pos_of_ne_zero fun h => (γ t).2 (Complex.ext ht h)
  have h1 := eVariationOn.edist_le γ (s := univ ∩ Icc 0 t) ⟨mem_univ 0, le_rfl, t.2.1⟩
    ⟨mem_univ t, t.2.1, le_rfl⟩
  have h2 := eVariationOn.edist_le γ (s := univ ∩ Icc t 1) ⟨mem_univ t, le_rfl, t.2.2⟩
    ⟨mem_univ 1, t.2.2, le_rfl⟩
  have h3 := eVariationOn.Icc_add_Icc γ (s := univ) (a := 0) (b := t) (c := 1) t.2.1 t.2.2
    (mem_univ t)
  rw [univ_inter_Icc, ← h] at h3
  have h4 := (add_le_add h1 h2).trans_eq h3
  rw [γ.source, γ.target, edist_dist, edist_dist, edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
    Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq] at h4
  have hlt (z : ℂ) (hz : z.re ^ 2 = 1) (hz' : z.im ^ 2 = (γ t).1.im ^ 2) : 1 < ‖z‖ := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply, ← sq, ← sq, hz, hz'] at this
    nlinarith [norm_nonneg z]
  have h5 := hlt (1 - γ t) (by simp [show (γ t).1.re = 0 from ht]) (by simp)
  have h6 := hlt (γ t - -1) (by simp [show (γ t).1.re = 0 from ht]) (by simp)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h4
  norm_num at h4 h5 h6
  linarith

end Published2.Metric.LengthSpaceSanity
