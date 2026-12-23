/-
The bands over two circles of the annulus are rotated onto the bands beside the torus of the knot.
-/
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.FlatUnknot
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Meridians

/-!
# Rotating the vertical bands onto the Clifford torus

The preimages of the circles `|v| = 19/20` and `|v| = 2/5` of the annulus lie in a page on the
two sides of the torus of the knot.  Turning back the pages and moving the radii carries their
vertical bands to the bands beside the torus of the knot.

## Main results

* `ConjectureProofs.DAHA.map_bookMap_cable_levelCurves`.
-/

open Set Function Metric Knot.SphereTube Manifold3.UnknotSurgery Skein Polynomial
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

/-- The unit sphere of four-space. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The Euclidean four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The two levels of the annulus. -/
def bookLevel : Fin 2 → ℝ := ![19 / 20, 2 / 5]

/-- The two levels are between `0` and `1` and are not the level of the knot. -/
theorem bookLevel_mem (i : Fin 2) : 0 < bookLevel i ∧ bookLevel i < 1 ∧ bookLevel i ≠ 4 / 5 := by
  fin_cases i <;> norm_num [bookLevel]

/-- The point of a level of the annulus. -/
theorem levelPoint_mem (i : Fin 2) (s : ℝ) :
    ((discRatioInv (bookLevel i * page (-(2 * π * s)))).re,
      (discRatioInv (bookLevel i * page (-(2 * π * s)))).im) ∈ Canon.Skein.twicePuncturedDisc := by
  obtain ⟨h0, h1, h5⟩ := bookLevel_mem i
  set v : ℂ := bookLevel i * page (-(2 * π * s))
  have hn : ‖v‖ = bookLevel i := by
    rw [norm_mul, norm_page, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hv1 : ‖v‖ < 1 := hn ▸ h1
  have h4 := pow_lt_pow_left₀ (norm_discRatioInv_lt hv1) (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply] at h4
  refine Canon.Skein.mem_twicePuncturedDisc_of (by simp only [] ; linarith) (fun e => h5 ?_)
    fun e => h0.ne' ?_
  · have e' : discRatioInv v = 2 := Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
    have := discRatio_discRatioInv hv1
    rw [e'] at this
    rw [← hn, ← this]
    norm_num [discRatio]
  · have e' : discRatioInv v = -2 := Complex.ext
      ((congrArg Prod.fst e).trans (by simp)) ((congrArg Prod.snd e).trans (by simp))
    have := discRatio_discRatioInv hv1
    rw [e'] at this
    rw [← hn, ← this]
    norm_num [discRatio]

/-- The curve over a level of the annulus. -/
def levelCurve (i : Fin 2) (s : ℝ) : Canon.Skein.twicePuncturedDisc :=
  ⟨_, levelPoint_mem i s⟩

/-- The ratio along the curve. -/
theorem discRatio_levelCurve (i : Fin 2) (s : ℝ) :
    discRatio (discPlane (levelCurve i s)) = bookLevel i * page (-(2 * π * s)) := by
  show discRatio (discRatioInv _) = _
  refine discRatio_discRatioInv ?_
  rw [norm_mul, norm_page, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (bookLevel_mem i).1.le]
  exact (bookLevel_mem i).2.1

/-- The vertical band over a level. -/
def levelVerticalBand (i : Fin 2) : ℝ × ℝ → Canon.Skein.twicePuncturedDisc × ℝ :=
  verticalBand (levelCurve i) (fun _ => 0) 1

/-- The curves over the two levels are simple closed curves. -/
theorem isCurveSystem_levelCurve : IsCurveSystem 𝓘(ℝ, ℝ × ℝ) levelCurve := by
  have hden : ∀ i s, (2 : ℂ) - bookLevel i * page (-(2 * π * s)) ≠ 0 := fun i s =>
    two_sub_ne_zero (by
      rw [norm_mul, norm_page, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (bookLevel_mem i).1.le]
      exact (bookLevel_mem i).2.1)
  set g : Fin 2 → ℝ → ℂ := fun i s => discRatioInv (bookLevel i * page (-(2 * π * s)))
  have hv : ∀ i : Fin 2, ∀ s, HasDerivAt (fun x : ℝ => (bookLevel i : ℂ) * page (-(2 * π * x)))
      ((bookLevel i : ℂ) * (page (-(2 * π * s)) * ((-(2 * π) : ℝ) * Complex.I))) s := fun i s => by
    have h1 : HasDerivAt (fun x : ℝ => -(2 * π * x)) (-(2 * π)) s := by
      exact (((hasDerivAt_id' s).const_mul (2 * π)).neg).congr_deriv (by ring)
    exact ((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul _
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => by
    simp only [g, discRatioInv, div_eq_mul_inv]
    have hp : ContDiff ℝ ∞ fun s : ℝ => (bookLevel i : ℂ) * page (-(2 * π * s)) :=
      contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
        ((Complex.ofRealCLM.contDiff.comp
          (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -(2 * π * s))).mul
          contDiff_const))
    exact ((contDiff_const.mul hp).sub contDiff_const).mul
      ((contDiff_const.sub hp).inv (hden i))
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (levelCurve i) := fun i =>
    (ContMDiff.subtypeVal_comp_iff _ _).1
      ((Complex.reCLM.contDiff.comp (hg i)).prodMk (Complex.imCLM.contDiff.comp (hg i))).contMDiff
  refine ⟨hc, fun i s => Subtype.ext ?_, fun i s h0 => ?_, fun i s t e => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  · have hp : page (-(2 * π * (s + 1))) = page (-(2 * π * s)) := by
      rw [← page_add_two_pi (-(2 * π * (s + 1)))]; ring_nf
    show ((discRatioInv _).re, (discRatioInv _).im) = ((discRatioInv _).re, (discRatioInv _).im)
    rw [hp]
  · -- the derivative of the inverse ratio does not vanish
    have h1 := mfderiv_comp s ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hc i).mdifferentiableAt (by simp))
    rw [h0, ContinuousLinearMap.comp_zero] at h1
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x => ((g i x).re, (g i x).im)) s = 0 := h1
    rw [mfderiv_eq_fderiv] at h2
    set d : ℂ := (bookLevel i : ℂ) * (page (-(2 * π * s)) * ((-(2 * π) : ℝ) * Complex.I))
    set e : ℂ := (8 * d * (2 - bookLevel i * page (-(2 * π * s))) -
      (8 * (bookLevel i * page (-(2 * π * s))) - 4) * -d) /
        (2 - bookLevel i * page (-(2 * π * s))) ^ 2
    have hd : HasDerivAt (g i) e s :=
      (((hv i s).const_mul 8).sub_const 4).div ((hv i s).const_sub 2) (hden i s)
    have hd' : HasDerivAt (fun x => ((g i x).re, (g i x).im)) (e.re, e.im) s :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd).prodMk
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd)
    have h3 := hd'.hasFDerivAt.fderiv
    rw [h2] at h3
    have h5 := (DFunLike.congr_fun h3 (1 : ℝ)).symm
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h5
    have h6 : e = 0 := Complex.ext (congrArg Prod.fst h5) (congrArg Prod.snd h5)
    have hd0 : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (bookLevel_mem i).1.ne')
      (mul_ne_zero (Complex.exp_ne_zero _)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 Real.two_pi_pos.ne'))
          Complex.I_ne_zero))
    simp only [e, div_eq_zero_iff, pow_eq_zero_iff two_ne_zero, hden i s, or_false] at h6
    exact hd0 (mul_left_cancel₀ (by norm_num : (12 : ℂ) ≠ 0) (by linear_combination h6))
  · have e' := congrArg (fun p : Canon.Skein.twicePuncturedDisc => discRatio (discPlane p)) e
    simp only [discRatio_levelCurve] at e'
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (bookLevel_mem i).1.ne') e')
    refine ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linear_combination this

/-- The vertical bands over the two levels form a family of bands. -/
theorem isBandFamily_levelVerticalBand :
    IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) levelVerticalBand := by
  refine isBandFamily_verticalBand_const (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
    isCurveSystem_levelCurve.1 isCurveSystem_levelCurve.2 isCurveSystem_levelCurve.3
    isCurveSystem_levelCurve.4 (fun i j hij ⟨t, t', e⟩ => absurd ?_ hij)
    isCurveSystem_levelCurve.5
  have e' := congrArg (fun p : Canon.Skein.twicePuncturedDisc => ‖discRatio (discPlane p)‖) e
  simp only [discRatio_levelCurve, norm_mul, norm_page, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (bookLevel_mem _).1.le] at e'
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [bookLevel] at e'

/-- The radius in the standard tube of a level of the annulus. -/
def levelRadius (ρ : ℝ) : ℝ := √(bookWeight ρ / (1 - bookWeight ρ))

/-- The profiles of the two sides. -/
def sideHeight : Fin 2 → ℝ := ![1, -1]

/-- The radius in the standard tube of a band beside the torus of the knot. -/
def sideRadius (i : Fin 2) (t : ℝ) : ℝ :=
  √2 * Real.exp (sideProfile (sideHeight i) t) /
    √(1 + Real.exp (sideProfile (sideHeight i) t) ^ 2)

/-- A smooth step from `0` to `1` with values between them. -/
def turnStep (u : ℝ) : ℝ := Real.sin (π / 2 * u) ^ 2

/-- The radius of the band of parameter `u`. -/
def turnRadius (u : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  (1 - turnStep u) * levelRadius (bookLevel i) + turnStep u * sideRadius i t

/-- The page of the band of parameter `u`. -/
def turnPage (u t : ℝ) : ℝ := (1 - turnStep u) * (2 * Real.arctan t)

/-- The band of parameter `u` in the coordinates of the standard tube. -/
def turnPoint (u : ℝ) (i : Fin 2) (p : ℝ × ℝ) : ℝ × ℂ :=
  (-(2 * π * p.1) + 3 * turnPage u p.2,
    (turnRadius u i p.2 : ℂ) * page (-(2 * π * p.1) + 4 * turnPage u p.2))

/-- The step lies in the unit interval. -/
theorem turnStep_mem (u : ℝ) : 0 ≤ turnStep u ∧ turnStep u ≤ 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

/-- The bands stay on their sides. -/
theorem turnRadius_sign (u : ℝ) (t : ℝ) :
    1 < turnRadius u 0 t ∧ 0 < turnRadius u 1 t ∧ turnRadius u 1 t < 1 := by
  have hσ : ∀ i : Fin 2, 0 < sideRadius i t ∧
      ((1 : ℝ) < sideRadius i t ↔ 0 < sideProfile (sideHeight i) t) ∧
      (sideRadius i t < 1 ↔ sideProfile (sideHeight i) t < 0) := fun i => by
    have he := Real.exp_pos (sideProfile (sideHeight i) t)
    refine ⟨by unfold sideRadius; positivity, ?_, ?_⟩
    · rw [sideRadius, one_lt_div (by positivity), Real.sqrt_lt' (by positivity), mul_pow,
        Real.sq_sqrt zero_le_two, ← Real.one_lt_exp_iff]
      constructor <;> intro h <;> nlinarith
    · rw [sideRadius, div_lt_one (by positivity), Real.lt_sqrt (by positivity), mul_pow,
        Real.sq_sqrt zero_le_two, ← Real.exp_lt_one_iff]
      constructor <;> intro h <;> nlinarith
  have h0 : 1 < levelRadius (bookLevel 0) := by
    rw [levelRadius, Real.lt_sqrt zero_le_one]
    norm_num [bookWeight, bookLevel]
  have h1 : levelRadius (bookLevel 1) < 1 := by
    rw [levelRadius, Real.sqrt_lt' one_pos]
    norm_num [bookWeight, bookLevel]
  have h1' : 0 < levelRadius (bookLevel 1) := Real.sqrt_pos.2 (by norm_num [bookWeight, bookLevel])
  obtain ⟨-, ha, -⟩ := hσ 0
  obtain ⟨hb, -, hc⟩ := hσ 1
  have hp := sideProfile_mem 1 t
  have hq := sideProfile_mem (-1) t
  have ha' : 1 < sideRadius 0 t := ha.2 (by simp [sideHeight]; linarith)
  have hc' : sideRadius 1 t < 1 := hc.2 (by simp [sideHeight]; linarith)
  obtain ⟨hu, hu'⟩ := turnStep_mem u
  unfold turnRadius
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hu') (sub_nonneg.2 h0.le), mul_nonneg hu
      (sub_nonneg.2 ha'.le)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hu') h1'.le, mul_nonneg hu hb.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 hu') (sub_nonneg.2 h1.le), mul_nonneg hu
      (sub_nonneg.2 hc'.le)]

/-- The radius is positive and not `1`. -/
theorem turnRadius_pos (u : ℝ) (i : Fin 2) (t : ℝ) :
    0 < turnRadius u i t ∧ turnRadius u i t ≠ 1 := by
  obtain ⟨h0, h1, h2⟩ := turnRadius_sign u t
  fin_cases i
  · exact ⟨zero_lt_one.trans h0, h0.ne'⟩
  · exact ⟨h1, h2.ne⟩

/-- The side radius increases. -/
theorem hasDerivAt_sideRadius (i : Fin 2) (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (sideRadius i) d t := by
  have ha : HasDerivAt (sideProfile (sideHeight i)) (1 / (1 + t ^ 2) / 4) t :=
    ((Real.hasDerivAt_arctan t).div_const 4).const_add _
  set E := Real.exp (sideProfile (sideHeight i) t)
  have hE : 0 < E := Real.exp_pos _
  have hS : 0 < √(1 + E ^ 2) := by positivity
  have h := ((ha.exp.const_mul (√2)).div (((ha.exp.pow 2).const_add 1).sqrt
    (by simp only [Pi.pow_apply]; positivity)) hS.ne')
  refine ⟨_, ?_, h⟩
  have hsq : √(1 + E ^ 2) * √(1 + E ^ 2) = 1 + E ^ 2 := Real.mul_self_sqrt (by positivity)
  rw [div_pos_iff]
  left
  refine ⟨?_, by positivity⟩
  set d := E * (1 / (1 + t ^ 2) / 4)
  have hd : 0 < d := by positivity
  have e : √2 * d * √(1 + E ^ 2) - √2 * E * (((2 : ℕ) : ℝ) * E ^ (2 - 1) * d / (2 * √(1 + E ^ 2))) =
      √2 * d / √(1 + E ^ 2) := by
    field_simp
    push_cast
    rw [Real.sq_sqrt (by positivity)]; ring
  simp only [Pi.pow_apply]
  rw [e]
  positivity

/-- The band of parameter `u` misses the knot. -/
theorem turnPoint_mem (u : ℝ) (i : Fin 2) (p : ℝ × ℝ) :
    tube 0 0 (turnPoint u i p) ∈ knot43.complement := by
  intro h
  obtain ⟨hn, -⟩ := (mem_carrier_knot43_iff _).1 h
  obtain ⟨h0, h1⟩ := turnRadius_pos u i p.2
  refine h1 ?_
  change ‖zCoord (tubeFun 0 _)‖ = ‖wCoord (tubeFun 0 _)‖ at hn
  rw [zCoord_tubeFun, wCoord_tubeFun, twist_zero, norm_mul, norm_mul, Complex.norm_real] at hn
  have hr : ‖(rho (turnPoint u i p))⁻¹‖ ≠ 0 := norm_ne_zero_iff.2 (inv_ne_zero (rho_pos _).ne')
  simpa [turnPoint, norm_page, Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, -Complex.ofReal_add,
    -Complex.ofReal_mul, -Complex.ofReal_neg, Complex.norm_real] using (mul_left_cancel₀ hr hn).symm

/-- The family from the bands over the pages to the bands beside the torus of the knot. -/
def turnBand (u : ℝ) (i : Fin 2) (p : ℝ × ℝ) : knot43.complement :=
  ⟨tube 0 0 (turnPoint u i p), turnPoint_mem u i p⟩

/-- The family is smooth. -/
theorem contDiff_turnPoint (i : Fin 2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => turnPoint q.1 i q.2 := by
  have hside : ContDiff ℝ ∞ (sideRadius i) := by
    have he : ContDiff ℝ ∞ fun t => Real.exp (sideProfile (sideHeight i) t) :=
      (contDiff_const.add (Real.contDiff_arctan.div_const 4)).exp
    exact (contDiff_const.mul he).div ((contDiff_const.add (he.pow 2)).sqrt fun t => by positivity)
      fun t => by positivity
  have hst : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => turnStep q.1 := by
    unfold turnStep; fun_prop
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => -(2 * π * q.2.1) := by fun_prop
  have hη : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => turnPage q.1 q.2.2 :=
    (contDiff_const.sub hst).mul (contDiff_const.mul (Real.contDiff_arctan.comp ht))
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => turnRadius q.1 i q.2.2 :=
    ((contDiff_const.sub hst).mul contDiff_const).add (hst.mul (hside.comp ht))
  exact (hs.add (contDiff_const.mul hη)).prodMk ((Complex.ofRealCLM.contDiff.comp hr).mul
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp (hs.add (contDiff_const.mul hη))).mul contDiff_const)))

/-- The band is immersed in the coordinates of the tube. -/
theorem injective_fderiv_turnPoint (u : ℝ) (i : Fin 2) (s t : ℝ) :
    Injective (fderiv ℝ (turnPoint u i) (s, t)) := by
  obtain ⟨d, hd, hσ⟩ := hasDerivAt_sideRadius i t
  set a := turnStep u
  have hR : HasDerivAt (turnRadius u i) (a * d) t := (hσ.const_mul a).const_add _
  have hP : HasDerivAt (turnPage u) ((1 - a) * (2 * (1 / (1 + t ^ 2)))) t :=
    ((Real.hasDerivAt_arctan t).const_mul 2).const_mul _
  set p₀ : ℝ × ℝ := (s, t)
  have hR2 := hR.comp_hasFDerivAt p₀ (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hP2 := hP.comp_hasFDerivAt p₀ (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hs2 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p₀)).const_mul (2 * π)).neg
  have hθ := hs2.add (hP2.const_mul 3)
  have hφ := hs2.add (hP2.const_mul 4)
  have hpage := ((Complex.ofRealCLM.hasFDerivAt.comp p₀ hφ).mul_const Complex.I).cexp
  have hζ := (Complex.ofRealCLM.hasFDerivAt.comp p₀ hR2).mul hpage
  have htot : HasFDerivAt (turnPoint u i) _ p₀ := hθ.prodMk hζ
  rw [htot.fderiv]
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨ds, dt⟩ hzero
  have hA := congrArg Prod.fst hzero
  have hB := congrArg Prod.snd hzero
  simp [p₀] at hA hB
  set η := (1 - a) * (2 * (1 + t ^ 2)⁻¹)
  set e := Complex.exp ((-(2 * (π : ℂ) * (s : ℂ)) + 4 * (turnPage u t : ℂ)) * Complex.I)
  have hB' : (((a * d * dt : ℝ) : ℂ) + ((turnRadius u i t * (-(2 * π * ds) + 4 * (η * dt)) : ℝ) : ℂ)
      * Complex.I) * e = 0 := by
    push_cast [η]
    linear_combination hB
  have hB'' := (mul_eq_zero.1 hB').resolve_right (Complex.exp_ne_zero _)
  have hre := congrArg Complex.re hB''
  have him := congrArg Complex.im hB''
  simp at hre him
  have hθ0 : -(2 * π * ds) + 3 * (η * dt) = 0 := by simp only [η]; linarith
  have hφ0 := him.resolve_left (turnRadius_pos u i t).1.ne'
  have hη : η * dt = 0 := by linarith
  have hds : ds = 0 := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have hdt : dt = 0 := by
    rcases hre with (h | h) | h
    · refine (mul_eq_zero.1 hη).resolve_left ?_
      simp only [η, h, sub_zero, one_mul]
      positivity
    · exact absurd h hd.ne'
    · exact h
  rw [hds, hdt]
  rfl

/-- Each member is a family of bands. -/
theorem isBandFamily_turnBand (u : ℝ) : IsBandFamily (𝓡 3) (turnBand u) := by
  have hF : ∀ i, ContDiff ℝ ∞ (turnPoint u i) := fun i =>
    (contDiff_turnPoint i).comp (contDiff_const.prodMk contDiff_id)
  have hval : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p => tube 0 0 (turnPoint u i p) := fun i =>
    ((tube 0).contMDiff_self 0).comp (hF i).contMDiff
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (turnBand u i) := fun i =>
    (ContMDiff.subtypeVal_comp_iff knot43.complement (turnBand u i)).1 (hval i)
  refine ⟨hsm, fun i s t => Subtype.ext ?_, fun i s t _ => ?_,
    fun i j s t s' t' ht ht' e => ?_, fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  · show tube 0 0 (turnPoint u i (s + 1, t)) = tube 0 0 (turnPoint u i (s, t))
    have h : turnPoint u i (s, t) =
        ((turnPoint u i (s + 1, t)).1 + 2 * π, (turnPoint u i (s + 1, t)).2) := by
      simp only [turnPoint]
      refine Prod.ext (by ring) ?_
      rw [← page_add_two_pi (-(2 * π * (s + 1)) + 4 * turnPage u t)]
      ring_nf
    rw [h, (tube 0).periodic]
  · -- the band is immersed
    have h1 := mfderiv_comp (s, t) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hsm i).mdifferentiableAt (by simp))
    refine Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : knot43.complement → S3) (turnBand u i (s, t))) ?_
    rw [← ContinuousLinearMap.coe_comp, ← h1]
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((tube 0 0) ∘ turnPoint u i) (s, t))
    rw [mfderiv_comp (s, t) (((tube 0).contMDiff_self 0).mdifferentiableAt (by simp))
      ((hF i).contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    refine ((tube 0).mfderiv_self_bijective 0 _).1.comp ?_
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_turnPoint u i s t
  · have e' : tube 0 0 (turnPoint u i (s, t)) = tube 0 0 (turnPoint u j (s', t')) :=
      congrArg Subtype.val e
    obtain ⟨-, hζ, k, hk⟩ := (tube 0).injective e'
    simp only at hζ hk
    have hn := congrArg norm hζ
    simp only [norm_mul, norm_page, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (turnRadius_pos _ _ _).1.le] at hn
    have hij : i = j := by
      obtain ⟨a0, a1, a2⟩ := turnRadius_sign u t
      obtain ⟨b0, b1, b2⟩ := turnRadius_sign u t'
      fin_cases i <;> fin_cases j <;> first | rfl | (simp at hn; linarith)
    subst hij
    rw [hn] at hζ
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (turnRadius_pos u i t').1.ne') hζ)
    have hm' : -(2 * π * s) + 4 * turnPage u t =
        -(2 * π * s') + 4 * turnPage u t' + m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have hdiff : turnPage u t - turnPage u t' = ((m - k : ℤ) : ℝ) * (2 * π) := by
      push_cast; linarith
    have hb : ∀ t : ℝ, |t| ≤ 1 → |turnPage u t| ≤ π / 2 := fun t ht => by
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      have h1' := Real.arctan_mono h1
      have h2' := Real.arctan_mono h2
      rw [Real.arctan_neg, Real.arctan_one] at h1'
      rw [Real.arctan_one] at h2'
      obtain ⟨hu, hu'⟩ := turnStep_mem u
      rw [turnPage, abs_mul, abs_of_nonneg (sub_nonneg.2 hu')]
      have : |2 * Real.arctan t| ≤ π / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (2 * Real.arctan t)]
    have hmk : m - k = 0 := by
      obtain ⟨a1, a2⟩ := abs_le.1 (hb t ht)
      obtain ⟨b1, b2⟩ := abs_le.1 (hb t' ht')
      have h5 : ((m - k : ℤ) : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h6 : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by nlinarith [Real.pi_pos]
      have h5' : m - k < 1 := by exact_mod_cast h5
      have h6' : -1 < m - k := by exact_mod_cast h6
      omega
    rw [hmk, Int.cast_zero, zero_mul, sub_eq_zero] at hdiff
    have htt : t = t' := by
      rcases eq_or_ne (turnStep u) 1 with h | h
      · have hs : StrictMono (sideRadius i) := strictMono_of_deriv_pos fun x => by
          obtain ⟨d, hd, hx⟩ := hasDerivAt_sideRadius i x
          rwa [hx.deriv]
        refine hs.injective ?_
        simpa [turnRadius, h] using hn
      · have h' := mul_left_cancel₀ (sub_ne_zero.2 h.symm) hdiff
        exact Real.arctan_injective (mul_left_cancel₀ two_ne_zero h')
    subst htt
    exact ⟨rfl, rfl, k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)⟩

/-- At the parameter `0` the family consists of the bands over the pages. -/
theorem turnBand_zero (i : Fin 2) (p : ℝ × ℝ) :
    turnBand 0 i p = bookMap (levelVerticalBand i p) := by
  obtain ⟨hρ0, hρ1, -⟩ := bookLevel_mem i
  refine Subtype.ext (Subtype.ext ?_)
  show tubeFun 0 _ =
    bookVec (discRatio (discPlane (levelCurve i p.1))) (2 * Real.arctan (0 + 1 * p.2))
  rw [← ofCoords_zCoord_wCoord (tubeFun 0 _), zCoord_tubeFun, wCoord_tubeFun, twist_zero,
    discRatio_levelCurve, bookVec, phase_real_mul hρ0,
    show phase (page (-(2 * π * p.1))) = page (-(2 * π * p.1)) by
      rw [phase, norm_page, Complex.ofReal_one, div_one],
    norm_mul, norm_page, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le, rho]
  obtain ⟨hw0, hw1⟩ := bookWeight_mem hρ0 hρ1
  set r := bookWeight (bookLevel i)
  have hq : 0 < 1 - r := sub_pos.2 hw1
  have hR : turnRadius 0 i p.2 = √(r / (1 - r)) := by
    simp [turnRadius, turnStep, levelRadius, r]
  have hP : turnPage 0 p.2 = 2 * Real.arctan p.2 := by simp [turnPage, turnStep]
  simp only [turnPoint, hR, hP, norm_mul, norm_page, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), zero_add, one_mul]
  rw [Real.sq_sqrt (div_pos hw0 hq).le, show 1 + r / (1 - r) = (1 - r)⁻¹ by field_simp; ring,
    Real.sqrt_inv, inv_inv]
  have hpg : ∀ (a b : ℝ) (n : ℕ), page (a + n * b) = page a * page b ^ n := fun a b n => by
    rw [page, page, page, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  congr 1
  · rw [← page, show (3 : ℝ) * (2 * Real.arctan p.2) = ((3 : ℕ) : ℝ) * (2 * Real.arctan p.2) by
      norm_num, hpg]
  · rw [show (4 : ℝ) * (2 * Real.arctan p.2) = ((4 : ℕ) : ℝ) * (2 * Real.arctan p.2) by norm_num,
      hpg, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hq.le, mul_div_cancel₀ _ hq.ne']

/-- At the parameter `1` the family consists of the bands beside the torus of the knot. -/
theorem turnBand_one (i : Fin 2) (p : ℝ × ℝ) : turnBand 1 i p = sideBands i p := by
  refine Subtype.ext ?_
  show tube 0 0 _ = levelBands (sideIndex i) p
  have h0 : turnPage 1 p.2 = 0 := by simp [turnPage, turnStep]
  have hR : turnRadius 1 i p.2 = sideRadius i p.2 := by simp [turnRadius, turnStep]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    show tube 0 0 _ = cliffordMap ((Circle.exp _, Circle.exp _), _)
    rw [cliffordMap_exp]
    simp only [turnPoint, h0, hR, page, sideRadius, sideHeight, levelProfiles, sideIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 2 <;> push_cast <;> ring_nf

/-- **The vertical bands over the two levels give the skeins beside the torus of the knot.** -/
theorem map_bookMap_cable_levelCurves
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) Canon.Skein.twicePuncturedDisc}
    (ho : (thickenedOrientation o).Preserves
      ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) bookMap) (A : ℂˣ) (i l : ℕ) :
    SkeinModule.map (thickenedOrientation o)
        ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) ℂ A bookMap
        (SkeinModule.mk (thickenedOrientation o) ℂ A
          (cable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) levelVerticalBand ![i, l])) =
      torusKnotSkein A i l := by
  rw [SkeinModule.map_mk_cable contMDiff_bookMap injective_bookMap ho
    isBandFamily_levelVerticalBand, torusKnotSkein, ← thread_X_pow, ← thread_X_pow,
    show (fun a p => bookMap (levelVerticalBand a p)) = turnBand 0 from
      funext fun a => funext fun p => (turnBand_zero a p).symm,
    show sideBands = turnBand 1 from funext fun a => funext fun p => (turnBand_one a p).symm]
  refine thread_eq_of_family _ A (fun a => ?_) (fun u _ => isBandFamily_turnBand u) _
  refine (ContMDiff.subtypeVal_comp_iff knot43.complement
    (fun p : ℝ × ℝ × ℝ => turnBand p.1 a p.2)).1 ?_
  exact ((tube 0).contMDiff_self 0).comp (contDiff_turnPoint a).contMDiff

end ConjectureProofs.DAHA

end
