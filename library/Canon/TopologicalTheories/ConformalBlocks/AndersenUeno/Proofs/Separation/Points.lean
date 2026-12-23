/-
The positions of the standard points in the collapse along the circle between them.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.Turns
import Canon.Lemmas.Bordism.SphereTorus.MarkedSphere

/-!
# Four standard points on two spheres

The eighth of a turn carries the great circle `x₁ = x₂` to the equator, so that its collapse is
the folding of the two halves.  A boost and a turn of each of the two spheres then make the four
points and the two poles the standard points of two spheres with three points each.

## Main definitions and results

* `FarTopology.ConformalBlocks.Separation.lowerTurn`, `upperTurn`: the maps of the two spheres.
* `FarTopology.ConformalBlocks.Separation.lowerMap`, `upperMap`: the collapse on the two halves.
-/

open BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open FarTopology.ConformalBlocks.StandardSpheres
open scoped Manifold ContDiff Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.Separation

/-- The eighth of a turn which makes the circle `x₁ = x₂` the equator. -/
def eighth : Sphere2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Sphere2 := rotate (-(Real.pi / 4))

/-- The parameter of the boosts. -/
def boostParameter : ℝ := Real.arsinh (√3)⁻¹

/-- The map of the first sphere. -/
def lowerTurn : Sphere2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Sphere2 := turn (5 * Real.pi / 6) (-boostParameter)

/-- The map of the second sphere. -/
def upperTurn : Sphere2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Sphere2 := turn (Real.pi / 2) boostParameter

/-- The collapse below the circle. -/
def lowerMap : Sphere2 → Sphere2 := lowerTurn ∘ lowerFold ∘ eighth

/-- The collapse above the circle. -/
def upperMap : Sphere2 → Sphere2 := upperTurn ∘ upperFold ∘ eighth

/-- The hyperbolic sine of the parameter. -/
theorem sinh_boostParameter : Real.sinh boostParameter = √3 / 3 := by
  rw [boostParameter, Real.sinh_arsinh]
  field_simp
  norm_num

/-- The hyperbolic cosine of the parameter. -/
theorem cosh_boostParameter : Real.cosh boostParameter = 2 * √3 / 3 := by
  rw [boostParameter, Real.cosh_arsinh,
    Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The cosine and the sine of `5π / 6`. -/
theorem cos_sin_five_pi_div_six :
    Real.cos (5 * Real.pi / 6) = -(√3 / 2) ∧ Real.sin (5 * Real.pi / 6) = 1 / 2 := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  exact ⟨rfl, rfl⟩

/-- The coordinates of a point through the eighth of a turn. -/
theorem eighth_apply (y : Sphere2) : (eighth y : E3) = !₂[(y : E3) 0,
    √2 / 2 * ((y : E3) 1 + (y : E3) 2), √2 / 2 * ((y : E3) 2 - (y : E3) 1)] := by
  rw [eighth, rotate_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ext i
  fin_cases i <;> simp <;> ring

/-- The height after the eighth of a turn. -/
theorem height_eighth (y : Sphere2) :
    height (eighth y) = √2 / 2 * ((y : E3) 2 - (y : E3) 1) := by
  show (eighth y : E3) 2 = _
  rw [eighth_apply]
  simp

/-- The coordinates of the image of a point under the map of the first sphere. -/
theorem lowerTurn_apply {y : Sphere2} {a b : ℝ} (h : (y : E3) = !₂[0, a, b])
    (hd : 2 - b ≠ 0) : (lowerTurn y : E3) =
      !₂[0, (-(3 / 2) * a + (1 / 2) * (1 - 2 * b)) / (2 - b),
        (√3 / 2 * a + √3 / 2 * (1 - 2 * b)) / (2 - b)] := by
  obtain ⟨hc, hs⟩ := cos_sin_five_pi_div_six
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have hq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [lowerTurn, turn_apply, h, Real.cosh_neg, Real.sinh_neg, cosh_boostParameter,
    sinh_boostParameter, hc, hs]
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_div]
  all_goals rw [show 2 * √3 / 3 + -(√3 / 3) * b = √3 / 3 * (2 - b) by ring, div_eq_div_iff
    (mul_ne_zero (by positivity) hd) hd]
  · ring
  · linear_combination (-(2 - b) * a / 6) * hq

/-- The coordinates of the image of a point under the map of the second sphere. -/
theorem upperTurn_apply {y : Sphere2} {a b : ℝ} (h : (y : E3) = !₂[0, a, b])
    (hd : 2 + b ≠ 0) : (upperTurn y : E3) =
      !₂[0, -(1 + 2 * b) / (2 + b), √3 * a / (2 + b)] := by
  have hq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [upperTurn, turn_apply, h, cosh_boostParameter, sinh_boostParameter, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_div]
  all_goals rw [show 2 * √3 / 3 + √3 / 3 * b = √3 / 3 * (2 + b) by ring, div_eq_div_iff
    (mul_ne_zero (by positivity) hd) hd]
  · ring
  · linear_combination (-(2 + b) * a / 3) * hq

/-- A standard point, as a point of the unit sphere. -/
abbrev point (n : ℕ) (j : Fin n) : Sphere2 := standardPoint n j

/-- The standard points in coordinates. -/
theorem standardPoint_apply (n : ℕ) (j : Fin n) : (point n j : E3) =
    !₂[0, Real.cos (standardAngle n j), Real.sin (standardAngle n j)] := by
  show (!₂[Real.sin 0, Real.cos 0 * Real.cos (standardAngle n j),
    Real.cos 0 * Real.sin (standardAngle n j)] : E3) = _
  simp

/-- The three standard points. -/
theorem standardPoint_three :
    (point 3 0 : E3) = !₂[0, 1, 0] ∧
    (point 3 1 : E3) = !₂[0, -(1 / 2), √3 / 2] ∧
    (point 3 2 : E3) = !₂[0, -(1 / 2), -(√3 / 2)] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [standardPoint_apply]
  · simp [standardAngle]
  · rw [show standardAngle 3 1 = Real.pi - Real.pi / 3 by simp [standardAngle]; ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  · rw [show standardAngle 3 2 = Real.pi / 3 + Real.pi by simp [standardAngle]; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]

/-- The four standard points. -/
theorem standardPoint_four :
    (point 4 0 : E3) = !₂[0, 1, 0] ∧ (point 4 1 : E3) = !₂[0, 0, 1] ∧
    (point 4 2 : E3) = !₂[0, -1, 0] ∧ (point 4 3 : E3) = !₂[0, 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [standardPoint_apply]
  · simp [standardAngle]
  · rw [show standardAngle 4 1 = Real.pi / 2 by simp [standardAngle]; ring]
    simp
  · rw [show standardAngle 4 2 = Real.pi by simp [standardAngle]; ring]
    simp
  · rw [show standardAngle 4 3 = Real.pi / 2 + Real.pi by simp [standardAngle]; ring,
      Real.cos_add_pi, Real.sin_add_pi]
    simp

/-- The north pole of the first sphere goes to its last standard point. -/
theorem lowerTurn_north : lowerTurn north = point 3 2 := by
  refine Subtype.ext ?_
  rw [lowerTurn_apply (a := 0) (b := 1) (by ext i; fin_cases i <;> simp [north]) (by norm_num)]
  refine Eq.trans ?_ standardPoint_three.2.2.symm
  ext i
  fin_cases i <;> simp <;> ring

/-- The south pole of the second sphere goes to its first standard point. -/
theorem upperTurn_south : upperTurn south = point 3 0 := by
  refine Subtype.ext ?_
  rw [upperTurn_apply (a := 0) (b := -1) (by ext i; fin_cases i <;> simp [south]) (by norm_num)]
  refine Eq.trans ?_ standardPoint_three.1.symm
  ext i
  fin_cases i <;> norm_num

/-- The first and the last of four points lie below the circle, the middle ones above. -/
theorem height_eighth_standardPoint (j : Fin 4) :
    (height (eighth (point 4 j)) < 0 ↔ j = 0 ∨ j = 3) ∧
      height (eighth (point 4 j)) ≠ 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := standardPoint_four
  have hs : (0 : ℝ) < √2 / 2 := by positivity
  rw [height_eighth]
  fin_cases j
  · rw [show ((point 4 (⟨0, by norm_num⟩ : Fin 4)) : E3) = _ from h0]
    simp
  · rw [show ((point 4 (⟨1, by norm_num⟩ : Fin 4)) : E3) = _ from h1]
    simp [hs.le]
  · rw [show ((point 4 (⟨2, by norm_num⟩ : Fin 4)) : E3) = _ from h2]
    simp [hs.le]
  · rw [show ((point 4 (⟨3, by norm_num⟩ : Fin 4)) : E3) = _ from h3]
    simp

/-- The folded eighth turn of a point with `x₀ = 0`. -/
theorem fold_eighth_apply {e : ℝ} (he : e = 1 ∨ e = -1) {y : Sphere2} {a b : ℝ}
    (h : (y : E3) = !₂[0, a, b]) :
    (fold he (eighth y) : E3) = !₂[0, e * (b ^ 2 - a ^ 2), e * ((b - a) ^ 2 - 1)] := by
  have hq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [coe_fold, foldVec, eighth_apply, h]
  ext i
  fin_cases i
  · simp
  · simp
    left
    linear_combination ((b ^ 2 - a ^ 2) / 2) * hq
  · simp
    left
    linear_combination ((b - a) ^ 2 / 2) * hq

/-- The collapse below the circle, on a point. -/
theorem lowerMap_apply (y : Sphere2) : lowerMap y = lowerTurn (fold (Or.inr rfl) (eighth y)) :=
  congrFun (show lowerMap = fun y => lowerTurn (fold (Or.inr rfl) (eighth y)) from rfl) y

/-- The collapse above the circle, on a point. -/
theorem upperMap_apply (y : Sphere2) : upperMap y = upperTurn (fold (Or.inl rfl) (eighth y)) :=
  congrFun (show upperMap = fun y => upperTurn (fold (Or.inl rfl) (eighth y)) from rfl) y

/-- **The collapse takes the four points to standard points.** -/
theorem map_standardPoint_four :
    lowerMap (point 4 0) = point 3 1 ∧
    lowerMap (point 4 3) = point 3 0 ∧
    upperMap (point 4 1) = point 3 1 ∧
    upperMap (point 4 2) = point 3 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := standardPoint_four
  obtain ⟨t0, t1, t2⟩ := standardPoint_three
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext ?_
  · refine (congrArg Subtype.val (lowerMap_apply _)).trans ((lowerTurn_apply
      (fold_eighth_apply (Or.inr rfl) h0) ?_).trans (Eq.trans ?_ t1.symm))
    · norm_num
    · ext i
      fin_cases i <;> norm_num
  · refine (congrArg Subtype.val (lowerMap_apply _)).trans ((lowerTurn_apply
      (fold_eighth_apply (Or.inr rfl) h3) ?_).trans (Eq.trans ?_ t0.symm))
    · norm_num
    · ext i
      fin_cases i <;> norm_num
  · refine (congrArg Subtype.val (upperMap_apply _)).trans ((upperTurn_apply
      (fold_eighth_apply (Or.inl rfl) h1) ?_).trans (Eq.trans ?_ t1.symm))
    · norm_num
    · ext i
      fin_cases i <;> norm_num
  · refine (congrArg Subtype.val (upperMap_apply _)).trans ((upperTurn_apply
      (fold_eighth_apply (Or.inl rfl) h2) ?_).trans (Eq.trans ?_ t2.symm))
    · norm_num
    · ext i
      fin_cases i <;> simp <;> ring

/-- Below the circle the collapse is axial. -/
theorem isAxialAt_lowerMap {y : Sphere2} (h : height (eighth y) < 0) : IsAxialAt lowerMap y :=
  (IsAxialAt.comp (isAxialAt_turn _ _ _) ((isAxialAt_fold (Or.inr rfl)
    (show 0 < (-1 : ℝ) * height (eighth y) by linarith)).comp (isAxialAt_rotate _ _)
      eighth.continuous) ((contMDiff_fold _).continuous.comp eighth.continuous) :)

/-- Above the circle the collapse is axial. -/
theorem isAxialAt_upperMap {y : Sphere2} (h : 0 < height (eighth y)) : IsAxialAt upperMap y :=
  (IsAxialAt.comp (isAxialAt_turn _ _ _) ((isAxialAt_fold (Or.inl rfl)
    (show 0 < (1 : ℝ) * height (eighth y) by linarith)).comp (isAxialAt_rotate _ _)
      eighth.continuous) ((contMDiff_fold _).continuous.comp eighth.continuous) :)

/-- The collapse below the circle is smooth. -/
theorem contMDiff_lowerMap : ContMDiff (𝓡 2) (𝓡 2) ∞ lowerMap :=
  lowerTurn.contMDiff.comp ((contMDiff_fold _).comp eighth.contMDiff)

/-- The collapse above the circle is smooth. -/
theorem contMDiff_upperMap : ContMDiff (𝓡 2) (𝓡 2) ∞ upperMap :=
  upperTurn.contMDiff.comp ((contMDiff_fold _).comp eighth.contMDiff)

/-- A map of the plane whose first radius climbs from a standard point carries the first
direction to the standard one. -/
theorem exists_mfderiv_radius {F : EuclideanSpace ℝ (Fin 2) → Sphere2}
    (hF : ContMDiff (𝓡 2) (𝓡 2) ∞ F) (hc : IsClimbing fun t : ℝ => F (t • polar 1 0)) {n : ℕ}
    {j : Fin n} (h0 : F 0 = point n j) :
    ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) F 0 (polar 1 0) : EuclideanSpace ℝ (Fin 2)) =
      c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  have hl : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => t • polar 1 0 :=
    (contDiff_id.smul contDiff_const).contMDiff
  obtain ⟨c, hc', hv⟩ := hc.exists_mfderiv_eq_smul ((congrArg F (zero_smul ℝ _)).trans h0)
    ((hF.comp hl).mdifferentiableAt (by simp))
  refine ⟨c, hc', Eq.trans ?_ hv⟩
  have h := mfderiv_comp_apply_of_eq (0 : ℝ) (hF.mdifferentiableAt (by simp))
    (hl.mdifferentiableAt (x := (0 : ℝ)) (by simp)) (zero_smul ℝ (polar 1 0)) (1 : ℝ)
  have he : HasFDerivAt (fun t : ℝ => t • polar 1 0)
      (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ) • polar 1 0)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (polar 1 0)).hasFDerivAt
  rw [mfderiv_eq_fderiv (f := fun t : ℝ => t • polar 1 0), he.fderiv] at h
  exact (congrArg _ (((ContinuousLinearMap.toSpanSingleton_apply ℝ _ _).trans (one_smul ℝ _)).trans
    (one_smul ℝ _)).symm).trans h.symm

/-- The first radius of the chart at the north pole climbs. -/
theorem isClimbing_northChart : IsClimbing fun t : ℝ => northChart (t • polar 1 0) := by
  refine ⟨fun t => ?_, fun t => 4 / (t ^ 2 + 4), (continuous_const.div
    ((continuous_pow 2).add continuous_const) fun t =>
      (show (0 : ℝ) < t ^ 2 + 4 by positivity).ne').continuousAt, by norm_num, fun t => ?_⟩
  · simp [IsMirror, northChart, polar, neg_div]
  · simp [northChart, polar]
    ring

/-- The first radius of the chart at the south pole climbs. -/
theorem isClimbing_southChart : IsClimbing fun t : ℝ => southChart (t • polar 1 0) := by
  refine ⟨fun t => ?_, fun t => 4 / (t ^ 2 + 4), (continuous_const.div
    ((continuous_pow 2).add continuous_const) fun t =>
      (show (0 : ℝ) < t ^ 2 + 4 by positivity).ne').continuousAt, by norm_num, fun t => ?_⟩
  · simp [IsMirror, southChart, polar, neg_div]
  · simp [southChart, polar]
    ring

/-- The first radius at the pole of the first sphere goes in the standard direction. -/
theorem exists_mfderiv_lowerTurn_northChart :
    ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) (lowerTurn ∘ northChart) 0 (polar 1 0) :
      EuclideanSpace ℝ (Fin 2)) = c • (standardVector 3 2 : EuclideanSpace ℝ (Fin 2)) :=
  exists_mfderiv_radius (lowerTurn.contMDiff.comp contMDiff_northChart)
    (isClimbing_northChart.map (isAxialAt_turn _ _ _) (contMDiff_northChart.continuous.comp
      (continuous_id.smul continuous_const)).continuousAt)
    ((congrArg lowerTurn northChart_zero).trans lowerTurn_north)

/-- The first radius at the pole of the second sphere goes in the standard direction. -/
theorem exists_mfderiv_upperTurn_southChart :
    ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) (upperTurn ∘ southChart) 0 (polar 1 0) :
      EuclideanSpace ℝ (Fin 2)) = c • (standardVector 3 0 : EuclideanSpace ℝ (Fin 2)) :=
  exists_mfderiv_radius (upperTurn.contMDiff.comp contMDiff_southChart)
    (isClimbing_southChart.map (isAxialAt_turn _ _ _) (contMDiff_southChart.continuous.comp
      (continuous_id.smul continuous_const)).continuousAt)
    ((congrArg upperTurn southChart_zero).trans upperTurn_south)

end FarTopology.ConformalBlocks.Separation

end
