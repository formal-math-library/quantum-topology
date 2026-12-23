import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand

/-!
# Polar coordinates on the first handle of the standard surface

Left of abscissa `19 / 4` only the rim and the first hole bend the profile, which is there a
positive multiple of the product of their two factors. Seen from the centre of the hole a ray runs
from the hole to the rim, so the angle of the ray and an angle on the circle over it identify this
part of the surface with an open part of the torus without the point over the rim in the direction
of the positive axis. Moving towards the axes of the torus decreases the abscissa as long as it
exceeds the centre of the hole.

## Main definitions

* `Canon.StandardSurface.polarPoint`: the point of space with given angles.
* `Canon.StandardSurface.polarRegion`: the angles of abscissa less than `19 / 4`.
* `Canon.StandardSurface.polarMap`: the points of the surface with these angles.

## Main results

* `Canon.StandardSurface.contMDiff_polarMap`, `Canon.StandardSurface.injective_polarMap`,
  `Canon.StandardSurface.bijective_mfderiv_polarMap`: the identification;
* `Canon.StandardSurface.exists_polarMap_eq`: it reaches every point left of `19 / 4`;
* `Canon.StandardSurface.polarPoint_le_max`: the abscissa decreases towards the axes.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.Skein.Torus

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

variable (g) in
/-- The distance from the centre of the first hole to the rim along a ray of cosine `c`; the
opposite ray has the cosine `-c`. -/
def rayRim (c : ℝ) : ℝ := √((3 * (g : ℝ) + 2) ^ 2 - 9 + 9 * c ^ 2) - 3 * c

variable (g) in
/-- The stretch of the height over the point at distance `t` on the ray of cosine `c`. -/
def rayStretch (c t : ℝ) : ℝ :=
  √(collarRatio (t ^ 2 - 1) * collarRatio ((rayRim g c - t) * (t + rayRim g (-c))) / edge *
    ((t + 1) * (t + rayRim g (-c))))

variable (g) in
/-- The distance from the centre of the hole at an angle of the circle over a ray of cosine `c`. -/
def rayDist (c : ℝ) (w : ℂ) : ℝ := (1 + rayRim g c) / 2 - (rayRim g c - 1) / 2 * w.re

variable (g) in
/-- The point of space with given coordinates of the two angles. -/
def polarSpace (w : ℂ × ℂ) : Space :=
  !₂[3 + -w.1.re * rayDist g (-w.1.re) w.2, -w.1.im * rayDist g (-w.1.re) w.2,
    w.2.im * ((rayRim g (-w.1.re) - 1) / 2) * rayStretch g (-w.1.re) (rayDist g (-w.1.re) w.2)]

variable (g) in
/-- The point of space with given angles of the torus: that of the ray, and that on the circle
over the ray. -/
def polarPoint (z : Canon.Torus) : Space := polarSpace g ((z.1 : ℂ), (z.2 : ℂ))

variable (g) in
/-- The coordinates of the two angles of a point of space. -/
def polarAngles (q : Space) : ℂ × ℂ :=
  let t := √((q 0 - 3) ^ 2 + q 1 ^ 2)
  let c := (q 0 - 3) / t
  (((-c : ℝ) : ℂ) + ((-(q 1 / t) : ℝ) : ℂ) * Complex.I,
    ((((1 + rayRim g c) - 2 * t) / (rayRim g c - 1) : ℝ) : ℂ) +
      ((2 * q 2 / ((rayRim g c - 1) * rayStretch g c t) : ℝ) : ℂ) * Complex.I)

/-- The rim is beyond the hole on every ray. -/
theorem rayRim_spec (hg : 0 < g) {c : ℝ} (hc : c ^ 2 ≤ 1) :
    1 < rayRim g c ∧ 1 < rayRim g (-c) ∧ rayRim g (-c) - rayRim g c = 6 * c ∧
      rayRim g c * rayRim g (-c) = (3 * (g : ℝ) + 2) ^ 2 - 9 := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hq : 16 ≤ (3 * (g : ℝ) + 2) ^ 2 - 9 := by nlinarith
  obtain ⟨hc1, hc2⟩ := abs_le.1 (abs_le_of_sq_le_sq (by linarith : c ^ 2 ≤ (1 : ℝ) ^ 2) zero_le_one)
  set S := √((3 * (g : ℝ) + 2) ^ 2 - 9 + 9 * c ^ 2) with hS
  have hS2 : S ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - 9 + 9 * c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have e : rayRim g (-c) = S + 3 * c := by simp [rayRim, hS]
  rw [e]
  simp only [rayRim, ← hS]
  refine ⟨?_, ?_, by ring, by linear_combination hS2⟩ <;> nlinarith

/-- Left of abscissa `19 / 4` the profile is a multiple of the factors of the rim and the first
hole. -/
theorem profile_eq_mul_of_lt (hg : 0 < g) {q : Space} (hq : q 0 < 19 / 4) :
    profile g q = collarRatio (factor g (some ⟨0, hg⟩) q) * collarRatio (factor g none q) / edge *
      (factor g (some ⟨0, hg⟩) q * factor g none q) := by
  have hfar : ∀ l : Fin g, l ≠ ⟨0, hg⟩ → bump (1 - 2 * factor g (some l) q) = 0 := fun l hl => by
    refine bump_of_nonpos ?_
    have h : (1 : ℝ) ≤ (l : ℕ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => hl (Fin.ext h)
    simp only [factor]
    nlinarith [sq_nonneg (q 1)]
  rw [profile, Fintype.sum_option, Finset.sum_eq_single (⟨0, hg⟩ : Fin g)
    (fun l _ hl => hfar l hl) (fun h => absurd (Finset.mem_univ _) h)]
  set a := factor g (some ⟨0, hg⟩) q
  set b := factor g none q
  have he : edge ≠ 0 := edge_pos.ne'
  have ha := collarRatio_spec.2.2 a
  have hb := collarRatio_spec.2.2 b
  rw [show collarRatio a * collarRatio b / edge * (a * b) =
    (collarRatio a * a) * (collarRatio b * b) / edge by ring, ha, hb]
  rcases lt_or_ge a (1 / 2) with h | h
  · rw [bump_of_nonpos (t := 1 - 2 * b)
      (by linarith [half_le_factor (l := none) h (by simp)])]
    field_simp
    ring
  · rw [bump_of_nonpos (t := 1 - 2 * a) (by linarith)]
    field_simp
    ring

/-- The squares of the coordinates of a circle point. -/
private theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith

/-- The cosine of a ray. -/
private theorem neg_re_sq_le (z : Circle) : (-(z : ℂ).re) ^ 2 ≤ 1 := by
  nlinarith [re_sq_add_im_sq z, sq_nonneg (z : ℂ).im]

/-- The distance runs from the hole to the rim. -/
theorem rayDist_mem (hg : 0 < g) (z : Canon.Torus) :
    1 ≤ rayDist g (-(z.1 : ℂ).re) (z.2 : ℂ) ∧
      rayDist g (-(z.1 : ℂ).re) (z.2 : ℂ) ≤ rayRim g (-(z.1 : ℂ).re) := by
  obtain ⟨hT, -⟩ := rayRim_spec hg (neg_re_sq_le z.1)
  have := re_sq_add_im_sq z.2
  constructor <;> simp only [rayDist] <;>
    nlinarith [sq_nonneg (z.2 : ℂ).im, sq_nonneg ((z.2 : ℂ).re - 1),
      sq_nonneg ((z.2 : ℂ).re + 1)]

/-- The stretch of the height is positive over the points of a ray. -/
theorem rayStretch_pos (hg : 0 < g) {c t : ℝ} (hc : c ^ 2 ≤ 1) (ht : 0 < t) :
    0 < collarRatio (t ^ 2 - 1) * collarRatio ((rayRim g c - t) * (t + rayRim g (-c))) / edge *
      ((t + 1) * (t + rayRim g (-c))) ∧ 0 < rayStretch g c t := by
  have h := (rayRim_spec hg hc).2.1
  have h1 := collarRatio_spec.2.1 (t ^ 2 - 1)
  have h2 := collarRatio_spec.2.1 ((rayRim g c - t) * (t + rayRim g (-c)))
  have := edge_pos
  have : 0 < t + rayRim g (-c) := by linarith
  exact ⟨by positivity, Real.sqrt_pos.2 (by positivity)⟩

/-- The distance to the rim depends smoothly on the cosine. -/
theorem contDiff_rayRim (hg : 0 < g) : ContDiff ℝ ∞ (rayRim g) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  refine (ContDiff.sqrt (by fun_prop) fun c => ?_).sub (by fun_prop)
  nlinarith [sq_nonneg c]

/-- The stretch is smooth over the points of the rays. -/
theorem contDiffAt_rayStretch (hg : 0 < g) {c t : ℝ} (hc : c ^ 2 ≤ 1) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => rayStretch g v.1 v.2) (c, t) := by
  have hK := collarRatio_spec.1
  have hR := contDiff_rayRim hg
  exact ContDiffAt.sqrt (by fun_prop) (rayStretch_pos hg hc ht).1.ne'

/-- Near the torus the point depends smoothly on the angles. -/
theorem contMDiff_polarPoint (hg : 0 < g) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ (polarPoint g) := fun z => by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) := contMDiff_coe_sphere
  have hw : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞
      fun z : Canon.Torus => ((z.1 : ℂ), (z.2 : ℂ)) :=
    (hv.comp contMDiff_fst).prodMk_space (hv.comp contMDiff_snd)
  have hR := contDiff_rayRim hg
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hd : ContDiff ℝ ∞ fun w : ℂ × ℂ => rayDist g (-w.1.re) w.2 := by
    unfold rayDist
    fun_prop
  have hst : ContDiffAt ℝ ∞
      (fun w : ℂ × ℂ => rayStretch g (-w.1.re) (rayDist g (-w.1.re) w.2))
      ((z.1 : ℂ), (z.2 : ℂ)) :=
    (contDiffAt_rayStretch hg (neg_re_sq_le z.1) (by linarith [(rayDist_mem hg z).1])).comp
      ((z.1 : ℂ), (z.2 : ℂ)) (f := fun w : ℂ × ℂ => (-w.1.re, rayDist g (-w.1.re) w.2))
      (by fun_prop)
  refine ContMDiffAt.comp z (g := polarSpace g) ?_ (hw z)
  refine (contDiffAt_piLp 2 |>.2 fun i => ?_).contMDiffAt
  fin_cases i
  · simp [polarSpace]; fun_prop
  · simp [polarSpace]; fun_prop
  · simp [polarSpace]; fun_prop

/-- Left of `19 / 4` the point is on the surface. -/
theorem rounded_polarPoint (hg : 0 < g) {z : Canon.Torus}
    (hz : polarPoint g z 0 < 19 / 4) : rounded g (polarPoint g z) = 0 := by
  obtain ⟨-, -, h6, hq⟩ := rayRim_spec hg (neg_re_sq_le z.1)
  have ht := (rayDist_mem hg z).1
  have hS := (rayStretch_pos hg (neg_re_sq_le z.1)
    (lt_of_lt_of_le one_pos ht)).1
  rw [rounded, profile_eq_mul_of_lt hg hz, sub_eq_zero]
  simp only [polarPoint, polarSpace, factor, rayStretch] at ht hS ⊢
  simp only [Matrix.cons_val]
  have h1 := re_sq_add_im_sq z.1
  have h2 := re_sq_add_im_sq z.2
  set T := rayRim g (-(z.1 : ℂ).re)
  set T' := rayRim g (- -(z.1 : ℂ).re)
  set t := rayDist g (-(z.1 : ℂ).re) (z.2 : ℂ) with htd
  have e0 : ∀ x : ℝ, (3 + -(z.1 : ℂ).re * t - x) ^ 2 + (-(z.1 : ℂ).im * t) ^ 2 =
      t ^ 2 + (3 - x) * (3 - x - 2 * (z.1 : ℂ).re * t) := fun x => by
    linear_combination t ^ 2 * h1
  have er : (3 * (g : ℝ) + 2) ^ 2 -
      ((3 + -(z.1 : ℂ).re * t) ^ 2 + (-(z.1 : ℂ).im * t) ^ 2) = (T - t) * (t + T') := by
    linear_combination (-t ^ 2) * h1 + t * h6 - hq
  have ea : (3 + -(z.1 : ℂ).re * t - 3 * (((0 : ℕ) : ℝ) + 1)) ^ 2 +
      (-(z.1 : ℂ).im * t) ^ 2 - 1 = t ^ 2 - 1 := by
    linear_combination t ^ 2 * h1
  have ep : (t - 1) * (T - t) = (z.2 : ℂ).im ^ 2 * ((T - 1) / 2) ^ 2 := by
    simp only [htd, rayDist, T]
    linear_combination (-((T - 1) / 2) ^ 2) * h2
  rw [ea, er, mul_pow, Real.sq_sqrt hS.le, mul_pow]
  linear_combination
    (collarRatio (t ^ 2 - 1) * collarRatio ((T - t) * (t + T')) / edge *
      ((t + 1) * (t + T'))) * ep

/-- The angles of a point are read back from it. -/
theorem polarAngles_polarPoint (hg : 0 < g) (z : Canon.Torus) :
    polarAngles g (polarPoint g z) = ((z.1 : ℂ), (z.2 : ℂ)) := by
  set t := rayDist g (-(z.1 : ℂ).re) (z.2 : ℂ) with ht
  have ht0 : 0 < t := lt_of_lt_of_le one_pos (rayDist_mem hg z).1
  have hsq : √((polarPoint g z 0 - 3) ^ 2 + polarPoint g z 1 ^ 2) = t := by
    rw [← Real.sqrt_sq ht0.le]
    congr 1
    simp [polarPoint, polarSpace, ← ht]
    linear_combination t ^ 2 * re_sq_add_im_sq z.1
  have hc : (polarPoint g z 0 - 3) / t = -(z.1 : ℂ).re := by
    simp [polarPoint, polarSpace, ← ht, neg_div, mul_div_cancel_right₀ _ ht0.ne']
  obtain ⟨hT, -⟩ := rayRim_spec hg (neg_re_sq_le z.1)
  have hT' : rayRim g (-(z.1 : ℂ).re) - 1 ≠ 0 := by linarith
  have hS := (rayStretch_pos hg (neg_re_sq_le z.1) ht0).2.ne'
  simp only [polarAngles, hsq, hc]
  refine Prod.ext ?_ ?_
  · apply Complex.ext <;>
      simp [polarPoint, polarSpace, ← ht, neg_div, mul_div_cancel_right₀ _ ht0.ne']
  · apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_add]
    · simp only [ht, rayDist]
      field_simp
      ring
    · simp [polarPoint, polarSpace, ← ht]
      field_simp

variable (g) in
/-- The points of the punctured torus whose abscissa is less than `19 / 4`. -/
def polarRegion : TopologicalSpace.Opens punctured :=
  ⟨interior {z : punctured | polarPoint g z 0 < 19 / 4}, isOpen_interior⟩

/-- The region is given by the abscissa. -/
theorem mem_polarRegion (hg : 0 < g) {z : punctured} :
    z ∈ polarRegion g ↔ polarPoint g z 0 < 19 / 4 := by
  have hc : Continuous fun z : punctured => polarPoint g z 0 :=
    (PiLp.continuous_apply 2 _ 0).comp
      ((contMDiff_polarPoint hg).continuous.comp continuous_subtype_val)
  show z ∈ interior _ ↔ _
  rw [(isOpen_lt hc continuous_const).interior_eq]
  rfl

variable (g) in
/-- The point of the surface with given angles. -/
def polarMap (z : polarRegion g) : Surface g := ofPoint (base g) (polarPoint g z.1.1)

/-- The coordinates of that point. -/
theorem incl_polarMap (hg : 0 < g) (z : polarRegion g) :
    incl (polarMap g z) = polarPoint g z.1.1 :=
  incl_ofPoint _ (rounded_polarPoint hg ((mem_polarRegion hg).1 z.2))

/-- The map to the surface is smooth. -/
theorem contMDiff_polarMap (hg : 0 < g) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (polarMap g) := by
  refine contMDiff_of_incl ?_
  rw [show incl ∘ polarMap g = fun z => polarPoint g z.1.1 from funext (incl_polarMap hg)]
  exact (contMDiff_polarPoint hg).comp (contMDiff_subtype_val.comp contMDiff_subtype_val)

/-- The map to the surface is injective. -/
theorem injective_polarMap (hg : 0 < g) : Injective (polarMap g) := fun z w h => by
  have := congrArg (polarAngles g ∘ incl) h
  simp only [comp_apply, incl_polarMap hg, polarAngles_polarPoint hg, Prod.mk.injEq] at this
  exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)))

/-- The coordinates of the angles are smooth near the points of the model. -/
theorem contDiffAt_polarAngles (hg : 0 < g) {q : Space}
    (hq : 0 < (q 0 - 3) ^ 2 + q 1 ^ 2) : ContDiffAt ℝ ∞ (polarAngles g) q := by
  have ht := Real.sqrt_pos.2 hq
  have hc : ((q 0 - 3) / √((q 0 - 3) ^ 2 + q 1 ^ 2)) ^ 2 ≤ 1 := by
    rw [div_pow, Real.sq_sqrt hq.le, div_le_one hq]
    nlinarith [sq_nonneg (q 1)]
  have hR := contDiff_rayRim hg
  have hC : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hsqrt : ContDiffAt ℝ ∞ (fun q : Space => √((q 0 - 3) ^ 2 + q 1 ^ 2)) q :=
    ContDiffAt.sqrt (by fun_prop) hq.ne'
  have hcos : ContDiffAt ℝ ∞ (fun q : Space => (q 0 - 3) / √((q 0 - 3) ^ 2 + q 1 ^ 2)) q :=
    ContDiffAt.div (by fun_prop) hsqrt ht.ne'
  have hst : ContDiffAt ℝ ∞ (fun q : Space => rayStretch g
      ((q 0 - 3) / √((q 0 - 3) ^ 2 + q 1 ^ 2)) √((q 0 - 3) ^ 2 + q 1 ^ 2)) q :=
    (contDiffAt_rayStretch hg hc ht).comp q
      (f := fun q : Space => ((q 0 - 3) / √((q 0 - 3) ^ 2 + q 1 ^ 2),
        √((q 0 - 3) ^ 2 + q 1 ^ 2))) (hcos.prodMk hsqrt)
  have h1 : rayRim g ((q 0 - 3) / √((q 0 - 3) ^ 2 + q 1 ^ 2)) - 1 ≠ 0 := by
    linarith [(rayRim_spec hg hc).1]
  have h2 := (rayStretch_pos hg hc ht).2.ne'
  unfold polarAngles
  simp only
  fun_prop (disch := first | exact mul_ne_zero h1 h2 | assumption | exact ht.ne')

/-- The inclusion of the torus in pairs of complex numbers is an immersion. -/
private theorem injective_mfderiv_coe (z : Canon.Torus) :
    Injective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (Prod.map (fun w : Circle => (w : ℂ)) fun w : Circle => (w : ℂ)) z) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun w : Circle => (w : ℂ) := contMDiff_coe_sphere
  rw [mfderiv_prodMap (hd.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
  exact (injective_mvfderiv_subtypeVal_sphere z.1).prodMap
    (injective_mvfderiv_subtypeVal_sphere z.2)

/-- The map to the surface is an immersion. -/
theorem bijective_mfderiv_polarMap (hg : 0 < g) (z : polarRegion g) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) (polarMap g) z) := by
  refine (fun h => ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) (polarMap g) z).toLinearMap)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)).1 h⟩) ?_
  have hq : 0 < (incl (polarMap g z) 0 - 3) ^ 2 + incl (polarMap g z) 1 ^ 2 := by
    have ht := (rayDist_mem hg z.1.1).1
    rw [incl_polarMap hg]
    simp only [polarPoint, polarSpace, Matrix.cons_val]
    set t := rayDist g (-(z.1.1.1 : ℂ).re) (z.1.1.2 : ℂ)
    calc 0 < t ^ 2 := by positivity
      _ = _ := by linear_combination (-t ^ 2) * re_sq_add_im_sq z.1.1.1
  have hG : MDifferentiableAt (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (polarAngles g ∘ incl)
      (polarMap g z) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((contDiffAt_polarAngles hg hq).contMDiffAt.comp _
      contMDiff_incl.contMDiffAt).mdifferentiableAt (by simp)
  have hv : ∀ {M : Type} [TopologicalSpace M]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) M]
      [IsManifold ((𝓡 1).prod (𝓡 1)) ∞ M] (U : TopologicalSpace.Opens M) (x : U),
      Injective (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Subtype.val : U → M) x) :=
    fun U x => ((U.isLocalDiffeomorph_val (n := ∞) x).mfderivToContinuousLinearEquiv
      (by simp)).injective
  have hd1 := (contMDiff_subtype_val (I := (𝓡 1).prod (𝓡 1)) (n := ∞) (U := polarRegion g)
    ).mdifferentiableAt (x := z) (by simp)
  have hd2 := (contMDiff_subtype_val (I := (𝓡 1).prod (𝓡 1)) (n := ∞) (U := punctured)
    ).mdifferentiableAt (x := z.1) (by simp)
  have hcomp := mfderiv_comp z hG ((contMDiff_polarMap hg).mdifferentiableAt (by simp))
  have e : (polarAngles g ∘ incl) ∘ polarMap g =
      Prod.map (fun w : Circle => (w : ℂ)) (fun w : Circle => (w : ℂ)) ∘
        ((Subtype.val : punctured → Canon.Torus) ∘
          (Subtype.val : polarRegion g → punctured)) := funext fun w => by
    simp [incl_polarMap hg, polarAngles_polarPoint hg, Prod.map]
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun w : Circle => (w : ℂ) := contMDiff_coe_sphere
  have hcoe : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (Prod.map (fun w : Circle => (w : ℂ)) fun w : Circle => (w : ℂ)) z.1.1 :=
    (hd.prodMap hd).mdifferentiableAt (by simp)
  rw [e, mfderiv_comp z hcoe (hd2.comp z hd1), mfderiv_comp z hd2 hd1] at hcomp
  intro u v huv
  refine hv (polarRegion g) z (hv punctured z.1 (injective_mfderiv_coe z.1.1 ?_))
  have := congrArg (mfderiv (𝓡 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (polarAngles g ∘ incl)
    (polarMap g z)) huv
  exact ((DFunLike.congr_fun hcomp u).trans this).trans (DFunLike.congr_fun hcomp v).symm

/-- The abscissa of the puncture is at least five. -/
theorem five_le_polarPoint_puncture (hg : 0 < g) : 5 ≤ polarPoint g puncture 0 := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  simp [polarPoint, polarSpace, puncture, rayDist, rayRim, Circle.coe_exp]
  rw [Real.sqrt_sq (by positivity)]
  linarith

/-- Every point of the surface left of `19 / 4` has angles. -/
theorem exists_polarMap_eq (hg : 0 < g) {p : Surface g} (hp : incl p 0 < 19 / 4) :
    ∃ z : polarRegion g, polarMap g z = p := by
  have hsq := sq_height p
  rw [profile_eq_mul_of_lt hg hp] at hsq
  have hf := factor_incl_nonneg p (some ⟨0, hg⟩)
  have hr := factor_incl_nonneg p none
  simp only [factor, Nat.cast_zero, zero_add, mul_one] at hsq hf hr
  set q := incl p with hq
  have hpos : 0 < (q 0 - 3) ^ 2 + q 1 ^ 2 := by linarith
  set t := √((q 0 - 3) ^ 2 + q 1 ^ 2) with htdef
  have ht2 : t ^ 2 = (q 0 - 3) ^ 2 + q 1 ^ 2 := Real.sq_sqrt hpos.le
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 (by linarith)
  have ht : 0 < t := by linarith
  set c := (q 0 - 3) / t with hcdef
  set s := q 1 / t with hsdef
  have hx : q 0 - 3 = c * t := by rw [hcdef, div_mul_cancel₀ _ ht.ne']
  have hy : q 1 = s * t := by rw [hsdef, div_mul_cancel₀ _ ht.ne']
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hcdef, hsdef, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ ht.ne'), ht2]
  have hc : c ^ 2 ≤ 1 := by nlinarith
  obtain ⟨hT, hT', h6, hTT⟩ := rayRim_spec hg hc
  set T := rayRim g c
  set T' := rayRim g (-c)
  have er : (3 * (g : ℝ) + 2) ^ 2 - (q 0 ^ 2 + q 1 ^ 2) = (T - t) * (t + T') := by
    rw [show q 0 = 3 + c * t by linarith, hy]
    linear_combination (-t ^ 2) * hcs + t * h6 - hTT
  have ea : (q 0 - 3) ^ 2 + q 1 ^ 2 - 1 = t ^ 2 - 1 := by rw [ht2]
  rw [ea, er] at hsq
  have hA := (rayStretch_pos hg hc ht).1
  have hS := (rayStretch_pos hg hc ht).2
  set S := rayStretch g c t with hSdef
  have hS2 : S ^ 2 = collarRatio (t ^ 2 - 1) * collarRatio ((T - t) * (t + T')) / edge *
      ((t + 1) * (t + T')) := by rw [hSdef, rayStretch, Real.sq_sqrt hA.le]
  have hz : q 2 ^ 2 = S ^ 2 * ((t - 1) * (T - t)) := by
    rw [hS2, hsq]
    ring
  set u := ((1 + T) - 2 * t) / (T - 1) with hu
  set w := 2 * q 2 / ((T - 1) * S) with hw
  have hT1 : T - 1 ≠ 0 := by linarith
  have huw : u ^ 2 + w ^ 2 = 1 := by
    rw [hu, hw]
    field_simp
    linear_combination 4 * hz
  have mk : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∃ z : Circle, (z : ℂ) = a + b * Complex.I :=
    fun a b h => ⟨⟨_, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_def, Complex.normSq_add_mul_I, h, Real.sqrt_one])⟩, rfl⟩
  obtain ⟨z₁, hz₁⟩ := mk (-c) (-s) (by linarith)
  obtain ⟨z₂, hz₂⟩ := mk u w huw
  have hre : ((u : ℂ) + w * Complex.I).re = u ∧ ((u : ℂ) + w * Complex.I).im = w := by simp
  have hd : rayDist g c ((u : ℂ) + w * Complex.I) = t := by
    simp only [rayDist, hre.1]
    rw [hu]
    field_simp
    ring
  have hP : polarPoint g (z₁, z₂) = q := by
    ext i
    fin_cases i
    · simp [polarPoint, polarSpace, hz₁, hz₂, hd]; linarith
    · simp [polarPoint, polarSpace, hz₁, hz₂, hd, hy]
    · simp [polarPoint, polarSpace, hz₁, hz₂, hd, hre.2, ← hSdef]
      rw [hw]
      field_simp
      rfl
  have hne : ((z₁, z₂) : Canon.Torus) ∈ punctured := fun h => by
    rw [mem_singleton_iff] at h
    have := five_le_polarPoint_puncture hg
    rw [← h, hP] at this
    linarith
  refine ⟨⟨⟨_, hne⟩, (mem_polarRegion hg).2 (hP ▸ hp)⟩, isEmbedding_incl.injective ?_⟩
  rw [incl_polarMap hg]
  exact hP

/-- Towards the axes the abscissa decreases as long as it exceeds the centre of the hole. -/
theorem polarPoint_le_max (hg : 0 < g) {z w : Canon.Torus}
    (h₁ : (z.1 : ℂ).re ≤ (w.1 : ℂ).re) (h₂ : (z.2 : ℂ).re ≤ (w.2 : ℂ).re) :
    polarPoint g w 0 ≤ max 3 (polarPoint g z 0) := by
  simp only [polarPoint, polarSpace, Matrix.cons_val, PiLp.toLp_apply]
  have ht := rayDist_mem hg w
  set c' := -(w.1 : ℂ).re with hc'
  set c := -(z.1 : ℂ).re with hc
  rcases le_or_gt c' 0 with h | h
  · refine le_max_of_le_left ?_
    nlinarith [ht.1]
  refine le_max_of_le_right ?_
  have hcc : c' ≤ c := by linarith
  have hb : c ^ 2 ≤ 1 := neg_re_sq_le z.1
  have hb' : c' ^ 2 ≤ 1 := neg_re_sq_le w.1
  obtain ⟨hT, -, -, hTT⟩ := rayRim_spec hg hb
  obtain ⟨hT', -, -, hTT'⟩ := rayRim_spec hg hb'
  have hmono : c' * rayRim g c' ≤ c * rayRim g c := by
    set Q := (3 * (g : ℝ) + 2) ^ 2 - 9
    have hQ : 0 ≤ Q := by
      have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
      nlinarith
    have hs : c' * √(Q + 9 * c ^ 2) ≤ c * √(Q + 9 * c' ^ 2) := by
      refine (sq_le_sq₀ (by positivity)
        (mul_nonneg (h.le.trans hcc) (Real.sqrt_nonneg _))).1 ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [pow_le_pow_left₀ h.le hcc 2]
    have e : ∀ x, rayRim g (-x) = √(Q + 9 * x ^ 2) + 3 * x := fun x => by simp [rayRim, Q]
    have hk : c' * rayRim g (-c) ≤ c * rayRim g (-c') := by rw [e, e]; linarith
    have hp := (rayRim_spec hg hb).2.1
    have hp' := (rayRim_spec hg hb').2.1
    refine le_of_mul_le_mul_right (a := rayRim g (-c) * rayRim g (-c')) ?_ (by positivity)
    calc c' * rayRim g c' * (rayRim g (-c) * rayRim g (-c'))
        = c' * rayRim g (-c) * (rayRim g c' * rayRim g (-c')) := by ring
      _ ≤ c * rayRim g (-c') * (rayRim g c' * rayRim g (-c')) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ = c * rayRim g c * (rayRim g (-c) * rayRim g (-c')) := by
          rw [hTT', ← hTT]; ring
  have h01 : ∀ x : Circle, 0 ≤ (1 - (x : ℂ).re) / 2 ∧ (1 - (x : ℂ).re) / 2 ≤ 1 := fun x => by
    have := re_sq_add_im_sq x
    constructor <;> nlinarith [sq_nonneg (x : ℂ).im]
  obtain ⟨hl0, hl1⟩ := h01 z.2
  have hl : (1 - (w.2 : ℂ).re) / 2 ≤ (1 - (z.2 : ℂ).re) / 2 := by linarith
  have e : ∀ (x : ℝ) (v : ℂ), x * rayDist g x v =
      x + (1 - v.re) / 2 * (x * rayRim g x - x) := fun x v => by simp only [rayDist]; ring
  rw [e, e]
  nlinarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ c' * rayRim g c' - c' by nlinarith), mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hcc),
    mul_le_mul_of_nonneg_left hmono hl0]

end Canon.StandardSurface

end
