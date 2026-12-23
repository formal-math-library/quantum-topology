/-
The skeins of the complement of the torus knot of type (4, 3) on the two sides of its torus.
-/
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.SphereCable
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Clifford
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.LevelBands

/-!
# Skeins on the two sides of the torus of the knot

The torus knot of type `(4, 3)` is the curve of slope `(3, -4)` on the level `0` of the thickened
Clifford torus. `ConjectureProofs.DAHA.torusKnotSkein A i l` consists of `i` parallel copies of
the band of slope `(1, -1)` at positive and `l` at negative levels.

## Main definitions

* `ConjectureProofs.DAHA.knot43`, `ConjectureProofs.DAHA.sideBands`,
  `ConjectureProofs.DAHA.torusKnotSkein`.
-/

open Set Function Metric Skein Skein.QuantumTorus Polynomial Knot.SphereTube
open scoped Manifold ContDiff Real

noncomputable section

namespace ConjectureProofs.DAHA

/-- The torus knot of type `(4, 3)`. -/
def knot43 : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Knot.torusKnot 4 3 (by decide)

/-- The thickened Clifford torus in angular coordinates, through the standard tube. -/
theorem cliffordMap_exp (θ φ t : ℝ) :
    cliffordMap ((Circle.exp θ, Circle.exp φ), t) =
      tube 0 0 (-θ, ((√2 * Real.exp t / √(1 + Real.exp t ^ 2) : ℝ) : ℂ) *
        Complex.exp ((φ : ℂ) * Complex.I)) := by
  rw [cliffordMap, Lens.shell_exp, tubeFill_exp, unknotTube, Knot.Tube.conj_apply]
  congr 2
  rw [neg_neg, Real.exp_log (by positivity)]
  have h : (Real.exp t * Real.cos φ) ^ 2 + (-(Real.exp t * Real.sin φ)) ^ 2 = Real.exp t ^ 2 := by
    linear_combination (Real.exp t ^ 2) * Real.sin_sq_add_cos_sq φ
  rw [discPoint, h]
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_re,
      div_eq_mul_inv] <;> ring

/-- The knot is the curve of slope `(3, -4)` on the Clifford torus, backwards. -/
theorem knot43_apply (t : ℝ) :
    knot43 0 t = cliffordMap ((Circle.exp (-(3 * t)), Circle.exp (4 * t)), 0) := by
  rw [cliffordMap_exp, knot43, Knot.SphereTube.torusKnot_apply_eq_tube]
  congr 2
  · push_cast; ring
  · rw [Real.exp_zero]
    norm_num

/-- The thickened Clifford torus meets the knot only in its level `0`. -/
theorem eq_zero_of_cliffordMap_mem_carrier {p : (Circle × Circle) × ℝ}
    (h : cliffordMap p ∈ knot43.carrier) : p.2 = 0 := by
  rw [Knot.Link.carrier_eq_range] at h
  obtain ⟨t, ht⟩ := h
  rw [knot43_apply] at ht
  rw [← injective_cliffordMap ht]

/-- A profile of levels around `h`, with values at most `1 / 2` away from it. -/
def sideProfile (h : ℝ) (t : ℝ) : ℝ := h + Real.arctan t / 4

/-- The values of a side profile. -/
theorem sideProfile_mem (h t : ℝ) : h - 1 / 2 < sideProfile h t ∧ sideProfile h t < h + 1 / 2 := by
  have h₁ := Real.neg_pi_div_two_lt_arctan t
  have h₂ := Real.arctan_lt_pi_div_two t
  have h₃ := Real.pi_lt_four
  rw [sideProfile]
  constructor <;> linarith

/-- The three profiles of levels: above, at and below the torus of the knot. -/
def levelProfiles : Fin 3 → ℝ → ℝ := ![sideProfile 1, fun t => t / 4, sideProfile (-1)]

/-- The three profiles form a system of levels. -/
theorem isLevelSystem_levelProfiles : IsLevelSystem levelProfiles := by
  have hd : ∀ h : ℝ, ContDiff ℝ ∞ (sideProfile h) ∧ ∀ t, 0 < deriv (sideProfile h) t := fun h => by
    refine ⟨contDiff_const.add (Real.contDiff_arctan.div_const 4), fun t => ?_⟩
    have e : deriv (sideProfile h) t = 1 / (1 + t ^ 2) / 4 :=
      (((Real.hasDerivAt_arctan t).div_const 4).const_add h).deriv
    rw [e]
    positivity
  refine ⟨fun i => ?_, fun i t => ?_, fun i j hij t t' ht ht' => ?_⟩
  · fin_cases i
    · exact (hd 1).1
    · exact contDiff_id.div_const 4
    · exact (hd (-1)).1
  · fin_cases i
    · exact (hd 1).2 t
    · show 0 < deriv (fun x : ℝ => id x / 4) t
      rw [((hasDerivAt_id t).div_const 4).deriv]
      norm_num
    · exact (hd (-1)).2 t
  · have := sideProfile_mem 1 t
    have := sideProfile_mem (-1) t'
    obtain ⟨h₁, h₂⟩ := abs_le.1 ht
    obtain ⟨h₃, h₄⟩ := abs_le.1 ht'
    fin_cases i <;> fin_cases j <;> simp_all [levelProfiles] <;> linarith

/-- The three curves of slopes `(1, -1)`, `(3, -4)`, `(1, -1)` of the torus. -/
def levelCurves : Fin 3 → ℝ → Circle × Circle :=
  ![Torus.slopeParam 1 (-1), Torus.slopeParam 3 (-4), Torus.slopeParam 1 (-1)]

/-- The three curves are simple closed curves. -/
theorem isCurveSystem_levelCurves : IsCurveSystem ((𝓡 1).prod (𝓡 1)) levelCurves := by
  have h₁ : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  have h₂ : IsCoprime (3 : ℤ) (-4) := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t t' e => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩ <;> fin_cases i
  · exact Torus.contMDiff_slopeParam _ _
  · exact Torus.contMDiff_slopeParam _ _
  · exact Torus.contMDiff_slopeParam _ _
  · exact Torus.periodic_slopeParam _ _
  · exact Torus.periodic_slopeParam _ _
  · exact Torus.periodic_slopeParam _ _
  · exact Torus.mfderiv_slopeParam_ne_zero (Or.inl (by norm_num)) t
  · exact Torus.mfderiv_slopeParam_ne_zero (Or.inl (by norm_num)) t
  · exact Torus.mfderiv_slopeParam_ne_zero (Or.inl (by norm_num)) t
  · exact (Torus.slopeParam_eq_iff h₁).1 e
  · exact (Torus.slopeParam_eq_iff h₂).1 e
  · exact (Torus.slopeParam_eq_iff h₁).1 e

/-- The three bands around the Clifford torus in the sphere. -/
def levelBands (i : Fin 3) (p : ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  cliffordMap (levelBand (levelCurves i) (levelProfiles i) p)

/-- The three bands form a family of bands. -/
theorem isBandFamily_levelBands : IsBandFamily (𝓡 3) levelBands :=
  (isBandFamily_levelBand isCurveSystem_levelCurves isLevelSystem_levelProfiles).comp_of_preserves
    contMDiff_cliffordMap injective_cliffordMap preserves_cliffordMap

/-- The indices of the two bands off the torus of the knot. -/
def sideIndex : Fin 2 → Fin 3 := ![0, 2]

/-- The two bands off the torus of the knot miss the knot. -/
theorem levelBands_sideIndex_mem (i : Fin 2) (p : ℝ × ℝ) :
    levelBands (sideIndex i) p ∈ knot43.complement := by
  intro h
  have h0 : levelProfiles (sideIndex i) p.2 = 0 := eq_zero_of_cliffordMap_mem_carrier h
  have h₁ := sideProfile_mem 1 p.2
  have h₂ := sideProfile_mem (-1) p.2
  fin_cases i <;> simp [sideIndex, levelProfiles] at h0 <;> linarith

/-- The two bands of the complement on the sides of the torus of the knot. -/
def sideBands (i : Fin 2) (p : ℝ × ℝ) : knot43.complement :=
  ⟨levelBands (sideIndex i) p, levelBands_sideIndex_mem i p⟩

/-- The two bands of the complement form a family of bands. -/
theorem isBandFamily_sideBands : IsBandFamily (𝓡 3) sideBands := by
  have hv : IsBandFamily (𝓡 3) fun i p => levelBands (sideIndex i) p :=
    isBandFamily_levelBands.reindex fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all [sideIndex]
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (sideBands i) := fun i =>
    (ContMDiff.subtypeVal_comp_iff knot43.complement (sideBands i)).1 (hv.1 i)
  refine ⟨hsm, fun i s t => Subtype.ext (hv.2.1 i s t), fun i s t ht => ?_,
    fun i j s t s' t' ht ht' e => hv.2.2.2.1 i j s t s' t' ht ht' (congrArg Subtype.val e),
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  have h4 := hv.2.2.1 i s t ht
  change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Subtype.val ∘ sideBands i) (s, t)) at h4
  rw [mfderiv_comp (s, t) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hsm i).mdifferentiableAt (by simp))] at h4
  exact Function.Injective.of_comp h4

/-- `i` parallel copies of the band above the torus of the knot and `l` below it. -/
def torusKnotSkein (A : ℂˣ) (i l : ℕ) : KnotSkeinModule knot43 ℂ A :=
  SkeinModule.mk ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) ℂ A
    (cable (𝓡 3) sideBands ![i, l])

end ConjectureProofs.DAHA

end
