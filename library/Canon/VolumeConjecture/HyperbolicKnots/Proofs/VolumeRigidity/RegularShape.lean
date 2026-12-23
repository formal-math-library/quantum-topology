import Canon.Lemmas.Links2.Proofs.Hyperbolic.BlochWigner
import Canon.Manifold3.GromovNorm.Proofs.Proportionality
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.CrossRatio

/-!
# Simplices of nearly maximal volume

Among the ideal simplices the regular one alone has the largest volume, so a simplex with nearly
this volume is nearly regular.  Straight simplices that tend to an ideal one have almost its volume.

## Main definitions

* `KashaevVolumeConjecture.VolumeRigidity.simplexShape`: the shape of four points at infinity.
* `KashaevVolumeConjecture.VolumeRigidity.regularShape`: the shape of the regular ideal simplex.

## Main results

* `KashaevVolumeConjecture.VolumeRigidity.exists_norm_sub_regularShape_lt`
* `KashaevVolumeConjecture.VolumeRigidity.eventually_lt_straightVolume_smul`
-/

noncomputable section

open Hyperbolic Matrix FiniteTypeFoundations Filter Topology Set MeasureTheory
open Canon (coneSign coneMinor)
open Canon.IdealTetrahedron (idealForm)
open Canon.UpperHalfSpace3
open Manifold3.GromovThurston (v3_eq v3_pos)
open scoped MatrixGroups OnePoint Real

namespace KashaevVolumeConjecture.VolumeRigidity

/-- Angles of a triangle whose values of the Lobachevsky function have the largest sum are equal. -/
theorem eq_of_sum_lobachevsky_eq_v3 {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) (hv : lobachevsky α + lobachevsky β + lobachevsky γ = v3) : α = β := by
  have hsα := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hd := (hasDerivAt_lobachevsky_line (p := α) (d := 1) (t := 0) (by simpa using hsα.ne')).add
    (hasDerivAt_lobachevsky_line (p := β) (d := -1) (t := 0) (by simpa using hsβ.ne'))
  have hmax : IsLocalMax (fun s => lobachevsky (α + s * 1) + lobachevsky (β + s * -1)) 0 := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, -α < s ∧ s < β :=
      (eventually_gt_nhds (neg_neg_iff_pos.2 hα)).and (eventually_lt_nhds hβ)
    filter_upwards [h1] with s hs
    have := lobachevsky_add_add_le (α := α + s * 1) (β := β + s * -1) (γ := γ) (by linarith)
      (by linarith) hγ (by linarith)
    rw [← v3_eq, ← hv] at this
    simp only [zero_mul, add_zero]
    linarith
  have h0 := hmax.hasDerivAt_eq_zero hd
  simp only [zero_mul, add_zero, one_mul, neg_mul, neg_neg] at h0
  have h1 : Real.sin α = Real.sin β := by
    have := Real.log_injOn_pos (mem_Ioi.2 (mul_pos two_pos hsα)) (mem_Ioi.2 (mul_pos two_pos hsβ))
      (by linarith)
    linarith
  have h2 := Real.sin_sub_sin α β
  rw [h1, sub_self] at h2
  have h3 : 0 < Real.cos ((α + β) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h4 : Real.sin ((α - β) / 2) = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · linarith
    · exact absurd h h3.ne'
  have h5 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h4
  linarith

/-- The shape of the regular ideal simplex. -/
def regularShape : ℂ := angleVertex (π / 3) (π / 3) (π / 3)

/-- A shape above the real line has angles, which give the value of the Bloch–Wigner function. -/
theorem exists_angles {z : ℂ} (hz : 0 < z.im) : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
    α + β + γ = π ∧ angleVertex α β γ = z ∧
      Complex.blochWigner z = lobachevsky α + lobachevsky β + lobachevsky γ := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h, rfl⟩ := exists_angleVertex_eq hz
  have hne : angleVertex α β γ ≠ 0 ∧ angleVertex α β γ ≠ 1 :=
    ⟨fun e => by simp [e] at hz, fun e => by simp [e] at hz⟩
  refine ⟨α, β, γ, hα, hβ, hγ, h, rfl, ?_⟩
  rw [← wignerShape_eq_sum_lobachevsky hα hβ hγ h (z := ⟨_, hne⟩) rfl, ← blochWignerHom_symbol,
    FurtherNotions.UnorderedGluing.blochWignerHom_symbol_eq]

/-- Off the upper half-plane the Bloch–Wigner function is not positive. -/
theorem im_pos_of_blochWigner_pos {z : ℂ} (hz : 0 < Complex.blochWigner z) : 0 < z.im := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · obtain ⟨α, β, γ, hα, hβ, hγ, h, -, e⟩ := exists_angles (z := (starRingEnd ℂ) z)
      (by simpa using h)
    rw [blochWigner_conj] at e
    linarith [sum_lobachevsky_pos hα hβ hγ h]
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl h.symm⟩
    rw [FurtherTheory.QuadType.blochWigner_ofReal] at hz
    exact absurd hz (lt_irrefl _)
  · exact h

/-- The shape of the regular ideal simplex in Cartesian coordinates. -/
theorem regularShape_eq : regularShape = ⟨1 / 2, √3 / 2⟩ := by
  have h : Real.sin (π / 3) ≠ 0 := by rw [Real.sin_pi_div_three]; positivity
  rw [regularShape, angleVertex, div_self h, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp

/-- The equation of the shape of the regular ideal simplex. -/
theorem regularShape_sq : regularShape ^ 2 = regularShape - 1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [regularShape_eq, sq]
  apply Complex.ext <;> simp <;> nlinarith

/-- The volume of the regular ideal simplex. -/
theorem blochWigner_regularShape : Complex.blochWigner regularShape = v3 := by
  have hz : 0 < regularShape.im := by
    rw [regularShape_eq]
    positivity
  have hne : regularShape ≠ 0 ∧ regularShape ≠ 1 :=
    ⟨fun e => by simp [e] at hz, fun e => by simp [e] at hz⟩
  have h := wignerShape_eq_sum_lobachevsky (α := π / 3) (β := π / 3) (γ := π / 3) (by positivity)
    (by positivity) (by positivity) (by ring) (z := ⟨_, hne⟩) rfl
  rw [← blochWignerHom_symbol, FurtherNotions.UnorderedGluing.blochWignerHom_symbol_eq] at h
  rw [h, v3_eq]
  ring

/-- Three angles with nearly the largest sum of values are nearly equal. -/
theorem exists_mem_of_lt_sum_lobachevsky {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (π / 3, π / 3)) :
    ∃ δ > 0, ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = π →
      v3 - δ < lobachevsky α + lobachevsky β + lobachevsky γ → (α, β) ∈ U := by
  let F : ℝ × ℝ → ℝ := fun p => lobachevsky p.1 + lobachevsky p.2 + lobachevsky (π - p.1 - p.2)
  have hF : Continuous F := ((lobachevsky_continuous.comp continuous_fst).add
    (lobachevsky_continuous.comp continuous_snd)).add (lobachevsky_continuous.comp (by fun_prop))
  let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ π} \ interior U
  have hK : IsCompact K := by
    refine IsCompact.diff ?_ isOpen_interior
    refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (π, π))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro p ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, by show p.1 ≤ π; linarith, by show p.2 ≤ π; linarith⟩
  have hpi : ∀ x, lobachevsky x + lobachevsky (π - x) = 0 := fun x => by
    rw [show π - x = -x + π by ring, lobachevsky_add_pi, lobachevsky_neg, add_neg_cancel]
  have hlt : ∀ p ∈ K, F p < v3 := by
    rintro ⟨α, β⟩ ⟨⟨h1, h2, h3⟩, h4⟩
    simp only at h1 h2 h3
    simp only [F]
    rcases h1.eq_or_lt with rfl | h1
    · rw [lobachevsky_zero, zero_add, sub_zero, hpi]
      exact v3_pos
    rcases h2.eq_or_lt with rfl | h2
    · rw [lobachevsky_zero, add_zero, sub_zero, hpi]
      exact v3_pos
    rcases h3.eq_or_lt with h3 | h3
    · rw [show β = π - α by linarith, hpi, sub_self, lobachevsky_zero, add_zero]
      exact v3_pos
    have h5 := lobachevsky_add_add_le h1 h2 (γ := π - α - β) (by linarith) (by ring)
    rw [← v3_eq] at h5
    refine h5.lt_of_ne fun e => h4 ?_
    have e1 := eq_of_sum_lobachevsky_eq_v3 h1 h2 (by linarith) (by ring) e
    have e2 := eq_of_sum_lobachevsky_eq_v3 h2 (show 0 < π - α - β by linarith) h1 (by ring)
      (by linarith)
    rw [show α = π / 3 by linarith, show β = π / 3 by linarith]
    exact mem_interior_iff_mem_nhds.2 hU
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ p ∈ K, F p ≤ v3 - δ := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn h hF.continuousOn
      exact ⟨v3 - F p, sub_pos.2 (hlt p hp), fun q hq => by simpa using hmax hq⟩
  refine ⟨δ, hδ, fun α β γ hα hβ hγ h hz => ?_⟩
  obtain rfl : γ = π - α - β := by linarith
  by_contra hn
  exact hz.not_ge (hδ' (α, β) ⟨⟨hα.le, hβ.le, by simp only; linarith⟩,
    fun h => hn (interior_subset h)⟩)

/-- **The regular simplex is the only one of largest volume**: a shape with nearly this volume is
nearly regular. -/
theorem exists_norm_sub_regularShape_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℂ, v3 - δ < Complex.blochWigner z → ‖z - regularShape‖ < ε := by
  have h : Real.sin (π - π / 3 - π / 3) ≠ 0 := by
    rw [show π - π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three]
    positivity
  have hq : ContinuousAt (fun p : ℝ × ℝ => Real.sin p.2 / Real.sin (π - p.1 - p.2))
      (π / 3, π / 3) := ContinuousAt.div (by fun_prop) (by fun_prop) h
  have he : Continuous fun p : ℝ × ℝ => Complex.exp (p.1 * Complex.I) := by fun_prop
  have hc : ContinuousAt (fun p : ℝ × ℝ => ‖angleVertex p.1 p.2 (π - p.1 - p.2) - regularShape‖)
      (π / 3, π / 3) :=
    ((hq.ofReal.mul he.continuousAt).sub continuousAt_const).norm
  obtain ⟨δ, hδ, hδ'⟩ := exists_mem_of_lt_sum_lobachevsky
    (hc.eventually_lt continuousAt_const (g := fun _ => ε) (by
      rw [show π - π / 3 - π / 3 = π / 3 by ring]
      simpa [regularShape] using hε))
  refine ⟨min δ v3, lt_min hδ v3_pos, fun z hz => ?_⟩
  obtain ⟨α, β, γ, hα, hβ, hγ, h, rfl, e⟩ := exists_angles
    (im_pos_of_blochWigner_pos (z := z) (by linarith [min_le_right δ v3]))
  have := hδ' α β γ hα hβ hγ h (by linarith [min_le_left δ v3])
  rwa [mem_ofPred_eq, show π - α - β = γ by linarith] at this

/-- **Volumes do not drop in the limit**: simplices near a positive one have almost its volume. -/
theorem eventually_lt_straightVolume {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → Fin 4 → Fin 4 → ℝ} {w : Fin 4 → Fin 4 → ℝ} (hu : ∀ i k, IsConeForm (u i k))
    (hw : ∀ k, IsConeForm (w k)) (h : Tendsto u l (𝓝 w)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < straightVolume w) : ∀ᶠ i in l, c < straightVolume (u i) := by
  have hdet : 0 < (Matrix.of w).det := by
    have h1 := hc0.trans_lt hc
    rw [straightVolume_eq_det_mul hw] at h1
    have h2 : 0 < (Matrix.of w).det * gramVolume (formGram w) := by linarith
    exact pos_of_mul_pos_left h2 measureReal_nonneg
  have hcont : ∀ x : Fin 4 → ℝ, ∀ k, Continuous fun v : Fin 4 → Fin 4 → ℝ =>
      (Matrix.of v).det * coneMinor v x k := fun x k =>
    (continuous_id.matrix_det).mul ((continuous_id.matrix_updateRow k continuous_const).matrix_det)
  have hdet' : ∀ᶠ i in l, 0 < (Matrix.of (u i)).det := by
    have hc : Continuous fun v : Fin 4 → Fin 4 → ℝ => (Matrix.of v).det := continuous_id.matrix_det
    exact h.eventually (hc.continuousAt.eventually_const_lt hdet)
  have hone : ∀ {v : Fin 4 → Fin 4 → ℝ}, 0 < (Matrix.of v).det → ∀ x, coneSign v x =
      if ∀ k, 0 < (Matrix.of v).det * coneMinor v x k then 1 else 0 := fun {v} hv x => by
    rw [coneSign, sign_pos hv]
    rfl
  have hlim : Tendsto (fun i => ∫ p, min (coneSign w (lorentzPoint p) : ℝ)
      (coneSign (u i) (lorentzPoint p)) ∂hyperbolicMeasure) l (𝓝 (straightVolume w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => (coneSign w (lorentzPoint p) : ℝ)) (.of_forall fun i =>
        ((measurable_coneSign w).min (measurable_coneSign (u i))).aestronglyMeasurable) ?_
      (integrable_coneSign hw) (.of_forall fun p => ?_)
    · filter_upwards [hdet'] with i hi
      refine .of_forall fun p => ?_
      rw [hone hdet, hone hi]
      split_ifs <;> simp
    · rw [hone hdet]
      split_ifs with hp
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hdet', eventually_all.2 fun k => h.eventually
          ((hcont (lorentzPoint p) k).continuousAt.eventually_const_lt (hp k))] with i hi hik
        rw [hone hi, if_pos hik]
        simp
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hdet'] with i hi
        rw [hone hi]
        split_ifs <;> simp
  filter_upwards [hlim.eventually_const_lt hc] with i hi
  exact hi.trans_le (integral_mono ((integrable_coneSign hw).inf (integrable_coneSign (hu i)))
    (integrable_coneSign (hu i)) fun p => min_le_right _ _)

/-- The homogeneous coordinates of a point at infinity as a vector. -/
def coordVec (p : OnePoint ℂ) : Fin 2 → ℂ := ![(PreBloch.coord p).1, (PreBloch.coord p).2]

/-- The vector of a point at infinity is not zero. -/
theorem coordVec_ne_zero (p : OnePoint ℂ) : coordVec p ≠ 0 := fun h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  induction p using OnePoint.rec <;> simp [coordVec, PreBloch.coord] at h0 h1

/-- A matrix carries the vector of a point at infinity to a multiple of the vector of the image. -/
theorem exists_mulVec_coordVec (g : SL(2, ℂ)) (p : OnePoint ℂ) :
    ∃ r : ℂ, r ≠ 0 ∧ g.1 *ᵥ coordVec p = r • coordVec (moebiusAtInfinity g p) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := (det_fin_two _).symm.trans g.2
  have e : ∀ x y : ℂ, g.1 *ᵥ ![x, y] =
      ![g.1 0 0 * x + g.1 0 1 * y, g.1 1 0 * x + g.1 1 1 * y] := fun x y => by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  induction p using OnePoint.rec with
  | infty =>
    rw [moebiusAtInfinity, Kleinian.toGL_smul_infty]
    split_ifs with h
    · refine ⟨g.1 0 0, fun h0 => ?_, ?_⟩
      · simp [h0, show g.1 1 0 = 0 from h] at hdet
      · simp [coordVec, PreBloch.coord, e, h]
    · exact ⟨g.1 1 0, h, by simp [coordVec, PreBloch.coord, e, mul_div_cancel₀ _ h]⟩
  | coe z =>
    rw [moebiusAtInfinity, Kleinian.toGL_smul_coe]
    split_ifs with h
    · refine ⟨g.1 0 0 * z + g.1 0 1, fun h0 => one_ne_zero (α := ℂ) ?_, ?_⟩
      · linear_combination g.1 0 0 * h - g.1 1 0 * h0 - hdet
      · simp [coordVec, PreBloch.coord, e, h]
    · exact ⟨_, h, by simp [coordVec, PreBloch.coord, e, mul_div_cancel₀ _ h]⟩

/-- The signed volume of the ideal simplex on four points at infinity. -/
theorem straightVolume_coordVec (x : Fin 4 → OnePoint ℂ) :
    straightVolume (fun i => idealForm (coordVec (x i))) =
      -blochWignerHom (PreBloch.tupleSymbol x) := by
  refine (Canon.IdealTetrahedron.idealVolume_eq_straightVolume
    fun i => coordVec (x i)).symm.trans ?_
  rw [Canon.idealVolume, Published2.Links.BlochWigner.blochWigner_eq, blochWignerHom_tupleSymbol,
    ← blochWigner_inv]
  refine congrArg Complex.blochWigner ?_
  rw [PreBloch.crossRatio, inv_div, Canon.IdealTetrahedron.crossRatio]
  simp only [coordVec, Canon.IdealTetrahedron.vecDet, PreBloch.det, cons_val_zero, cons_val_one]
  congr 1 <;> ring

/-- The coordinate of the fourth of four points at infinity when the others are `∞`, `0`, `1`. -/
def simplexShape (x : Fin 4 → OnePoint ℂ) : ℂ := PreBloch.crossRatio (x 1) (x 0) (x 2) (x 3)

/-- The signed volume of an ideal simplex. -/
theorem blochWigner_simplexShape (x : Fin 4 → OnePoint ℂ) :
    Complex.blochWigner (simplexShape x) = -blochWignerHom (PreBloch.tupleSymbol x) := by
  have e : x = ![x 0, x 1, x 2, x 3] := funext fun i => by fin_cases i <;> rfl
  rw [← map_neg, e, ← PreBloch.tupleSymbol_swap_left, blochWignerHom_tupleSymbol]
  rfl

/-- The points of the axis from `0` to `∞`. -/
def axisPoint (n : ℕ) : Canon.UpperHalfSpace3 := ⟨0, n + 1, by positivity⟩

/-- The forms of the points of the axis tend to that of `∞`, up to factors. -/
theorem tendsto_smul_axisPoint : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • lorentzPoint (axisPoint n))
    atTop (𝓝 (idealForm (coordVec ∞))) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have e : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • lorentzPoint (axisPoint n) =
      ![1, ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹, 0, 0] := fun n => by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [lorentzPoint_eq]
    ext k
    fin_cases k <;> simp [axisPoint]
    field_simp
  simp only [e]
  rw [tendsto_pi_nhds]
  intro k
  rw [Canon.IdealTetrahedron.idealForm_apply]
  fin_cases k
  · simp [coordVec, PreBloch.coord]
  · simpa [coordVec, PreBloch.coord] using h.mul h
  · simp [coordVec, PreBloch.coord]
  · simp [coordVec, PreBloch.coord]

/-- **Large simplices have almost the volume of the ideal simplex** to which they tend. -/
theorem eventually_lt_straightVolume_smul (h : Fin 4 → SL(2, ℂ)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < Complex.blochWigner (simplexShape fun k => moebiusAtInfinity (h k) ∞)) :
    ∀ᶠ n in atTop, c < straightVolume fun k => lorentzPoint (h k • axisPoint n) := by
  choose r hr e using fun k => exists_mulVec_coordVec (h k) ∞
  have key := eventually_lt_straightVolume (l := atTop)
    (u := fun (n : ℕ) k => ((n : ℝ) + 1)⁻¹ • lorentzPoint (h k • axisPoint n))
    (w := fun k => congrMatrix (h k) *ᵥ idealForm (coordVec ∞)) (fun n k => ?_) (fun k => ?_) ?_
    hc0 ?_
  · refine key.mono fun n hn => ?_
    rwa [straightVolume_smul (c := fun _ => ((n : ℝ) + 1)⁻¹) fun k => by positivity] at hn
  · exact (lorentzPoint_mem _).1.smul (by positivity)
  · exact (Canon.IdealTetrahedron.isConeForm_idealForm (coordVec_ne_zero _)).congr _
  · rw [tendsto_pi_nhds]
    intro k
    simp only [lorentzPoint_smul, ← Matrix.mulVec_smul]
    exact ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp tendsto_smul_axisPoint
  · simp only [Canon.IdealTetrahedron.congrMatrix_mulVec_idealForm, e,
      Canon.IdealTetrahedron.idealForm_smul]
    rw [straightVolume_smul (c := fun k => Complex.normSq (r k))
      fun k => Complex.normSq_pos.2 (hr k), straightVolume_coordVec, ← blochWigner_simplexShape]
    exact hc

end KashaevVolumeConjecture.VolumeRigidity
