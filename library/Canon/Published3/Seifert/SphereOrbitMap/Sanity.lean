/-
Tests for the orbit maps of the weighted circle actions on the three-sphere.
-/
import Canon.Published3.Seifert.CircleAction
import Canon.Published3.Seifert.HopfMap
import Canon.Published3.Seifert.SphereOrbitMap

/-!
# Tests for `Published3.Seifert.sphereOrbitMap`

* It is continuous and onto, and its fibres are the orbits of the circle action
  (`continuous_sphereOrbitMap`, `sphereOrbitMap_surjective`, `sphereOrbitMap_eq_iff`).
* The fibre over `(1, 0, 0)` is the standard torus knot (`sphereOrbitMap_eq_iff_torusKnot`), the
  fibres over the poles are the circles `v = 0` and `u = 0` (`sphereOrbitMap_eq_north_iff`,
  `sphereOrbitMap_eq_south_iff`).
* For the weights `1, 1` it is the Hopf map (`coe_sphereOrbitMap_one_one`).
-/

namespace Published3.Seifert

open Metric
open scoped ComplexConjugate

/-- Complex numbers of the same absolute value differ by an element of the circle. -/
theorem exists_circle_mul_eq {z w : ℂ} (h : ‖w‖ = ‖z‖) : ∃ s : Circle, w = s * z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨1, by simpa using h⟩
  · refine ⟨⟨w / z, mem_sphere_zero_iff_norm.2 ?_⟩, (div_mul_cancel₀ w hz).symm⟩
    rw [norm_div, h, div_self (norm_ne_zero_iff.2 hz)]

/-- The elements of the circle have roots on the circle. -/
theorem exists_circle_zpow_eq {n : ℤ} (hn : n ≠ 0) (s : Circle) : ∃ θ : Circle, θ ^ n = s :=
  ⟨Circle.exp ((s : ℂ).arg / n), by
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn), Circle.exp_arg]⟩

/-- The horizontal coordinate turns by `s ^ b * t ^ (-a)` if `u` turns by `s` and `v` by `t`. -/
theorem orbitPhase_circle_mul (a b : ℤ) (s t : Circle) (u v : ℂ) :
    orbitPhase a b (s * u) (t * v) = (s ^ b * t ^ (-a) : Circle) * orbitPhase a b u v := by
  simp only [orbitPhase, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc, mul_zpow,
    Circle.coe_mul, Circle.coe_zpow]
  ring

/-- Property. The fibres are the orbits of the circle action with the weights `a` and `b`. -/
theorem sphereOrbitMap_eq_iff {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereOrbitMap a b x = sphereOrbitMap a b y ↔ sphereFibres a b x y := by
  have hx := norm_sq_add_norm_sq x
  have hy := norm_sq_add_norm_sq y
  change _ ↔ ∃ θ : Circle, (⟨y.1 0, y.1 1⟩ : ℂ) = (θ ^ a : Circle) * (⟨x.1 0, x.1 1⟩ : ℂ) ∧
    (⟨y.1 2, y.1 3⟩ : ℂ) = (θ ^ b : Circle) * (⟨x.1 2, x.1 3⟩ : ℂ)
  have h : sphereOrbitMap a b x = sphereOrbitMap a b y ↔
      orbitPhase a b ⟨x.1 0, x.1 1⟩ ⟨x.1 2, x.1 3⟩ = orbitPhase a b ⟨y.1 0, y.1 1⟩ ⟨y.1 2, y.1 3⟩ ∧
      ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 - ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 =
        ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖ ^ 2 - ‖(⟨y.1 2, y.1 3⟩ : ℂ)‖ ^ 2 := by
    constructor
    · intro h
      have h := congrArg (fun z => z.1.ofLp) h
      exact ⟨Complex.ext (congrFun h 0) (congrFun h 1), congrFun h 2⟩
    · rintro ⟨h1, h2⟩
      apply Subtype.ext
      simp only [sphereOrbitMap, h1, h2]
  rw [h]
  generalize (⟨x.1 0, x.1 1⟩ : ℂ) = u at *
  generalize (⟨x.1 2, x.1 3⟩ : ℂ) = v at *
  generalize (⟨y.1 0, y.1 1⟩ : ℂ) = u' at *
  generalize (⟨y.1 2, y.1 3⟩ : ℂ) = v' at *
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, rfl⟩ := exists_circle_mul_eq (z := u) (w := u')
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith))
    obtain ⟨t, rfl⟩ := exists_circle_mul_eq (z := v) (w := v')
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith))
    rcases eq_or_ne u 0 with rfl | hu
    · obtain ⟨θ, rfl⟩ := exists_circle_zpow_eq hb t
      exact ⟨θ, by simp⟩
    rcases eq_or_ne v 0 with rfl | hv
    · obtain ⟨θ, rfl⟩ := exists_circle_zpow_eq ha s
      exact ⟨θ, by simp⟩
    have h3 : s ^ b * t ^ (-a) = 1 := by
      have h0 : orbitPhase a b u v ≠ 0 := norm_ne_zero_iff.1 (by
        rw [norm_orbitPhase]
        positivity)
      rw [orbitPhase_circle_mul] at h1
      exact Circle.coe_eq_one.1 (mul_eq_right₀ h0 |>.1 h1.symm)
    rw [zpow_neg, mul_inv_eq_one] at h3
    obtain ⟨m, n, hmn⟩ := hab
    refine ⟨s ^ m * t ^ n, ?_, ?_⟩
    · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm n a, zpow_mul t, ← h3, ← zpow_mul, ← zpow_add,
        mul_comm b n, hmn, zpow_one]
    · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm m b, zpow_mul s, h3, ← zpow_mul, ← zpow_add,
        mul_comm a m, hmn, zpow_one]
  · rintro ⟨θ, rfl, rfl⟩
    rw [orbitPhase_circle_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
    simp [mul_comm a b, Circle.norm_coe]

/-- The function `|z| (z / |z|) ^ n` is continuous, at the point `0` too. -/
theorem continuous_norm_mul_zpow (n : ℤ) : Continuous fun z : ℂ => (‖z‖ : ℂ) * (z / ‖z‖) ^ n := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_)
      (by simpa using (continuous_norm (E := ℂ)).tendsto 0))
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [hw]
  · have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have hn : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)) z := by fun_prop
    exact hn.mul ((continuousAt_id.div hn hz').zpow₀ n (Or.inl (div_ne_zero hz hz')))

/-- Property. The orbit map is continuous. -/
theorem continuous_sphereOrbitMap (a b : ℤ) : Continuous (sphereOrbitMap a b) := by
  have hu : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨x.1 0, x.1 1⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hv : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨x.1 2, x.1 3⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hp : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      orbitPhase a b ⟨x.1 0, x.1 1⟩ ⟨x.1 2, x.1 3⟩ := by
    refine (((continuous_norm_mul_zpow b).comp hu).mul
      ((continuous_norm_mul_zpow (-a)).comp hv)).const_mul 2 |>.congr fun x => ?_
    simp only [orbitPhase, Pi.mul_apply, Function.comp_apply, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Complex.continuous_re.comp hp
  · exact Complex.continuous_im.comp hp
  · exact (hu.norm.pow 2).sub (hv.norm.pow 2)

/-- The horizontal coordinate for real and non-negative `u` and `v`. -/
theorem orbitPhase_ofReal (a b : ℤ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    orbitPhase a b r s = (2 * r * s : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr'
  · simp [orbitPhase]
  rcases eq_or_ne s 0 with rfl | hs'
  · simp [orbitPhase]
  simp [orbitPhase, abs_of_nonneg hr, abs_of_nonneg hs, hr', hs']

/-- The point of the three-sphere with given complex coordinates. -/
theorem exists_coord {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (⟨x.1 0, x.1 1⟩ : ℂ) = u ∧ (⟨x.1 2, x.1 3⟩ : ℂ) = v := by
  refine ⟨⟨!₂[u.re, u.im, v.re, v.im], ?_⟩, rfl, rfl⟩
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simpa [Complex.sq_norm, Complex.normSq_apply, ← sq, add_assoc] using h

/-- Property. Every point of the two-sphere is the image of an orbit. -/
theorem sphereOrbitMap_surjective {a b : ℤ} (hab : IsCoprime a b) :
    Function.Surjective (sphereOrbitMap a b) := by
  intro p
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨p.1 0, p.1 1⟩ := ⟨_, rfl⟩
  have hp : ‖w‖ ^ 2 + p.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 p.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
    simpa [hw, Complex.sq_norm, Complex.normSq_apply, ← sq] using h
  have h1 : 0 ≤ (1 + p.1 2) / 2 := by nlinarith [sq_nonneg ‖w‖]
  have h2 : 0 ≤ (1 - p.1 2) / 2 := by nlinarith [sq_nonneg ‖w‖]
  have h3 := Real.sq_sqrt h1
  have h4 := Real.sq_sqrt h2
  have h5 : 2 * √((1 + p.1 2) / 2) * √((1 - p.1 2) / 2) = ‖w‖ :=
    (sq_eq_sq₀ (by positivity) (norm_nonneg w)).1 (by
      rw [mul_pow, mul_pow, h3, h4]
      linarith)
  obtain ⟨c, hc⟩ := exists_circle_mul_eq (z := ‖w‖) (w := w) (by simp)
  obtain ⟨m, n, hmn⟩ := hab
  obtain ⟨x, hu, hv⟩ := exists_coord (u := (c ^ n : Circle) * √((1 + p.1 2) / 2))
    (v := (c ^ (-m) : Circle) * √((1 - p.1 2) / 2)) (by
      rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h3, h4]
      ring)
  have h6 : orbitPhase a b ⟨x.1 0, x.1 1⟩ ⟨x.1 2, x.1 3⟩ = w := by
    rw [hu, hv, orbitPhase_circle_mul, orbitPhase_ofReal _ _ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _), h5, ← zpow_mul, ← zpow_mul, ← zpow_add, neg_mul_neg, add_comm, hmn,
      zpow_one, ← hc]
  have h7 : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 - ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = p.1 2 := by
    rw [hu, hv, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h3,
      h4]
    ring
  rw [hw] at h6
  refine ⟨x, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · exact congrArg Complex.re h6
  · exact congrArg Complex.im h6
  · exact h7

/-- Value. The north pole is the image of the orbit `v = 0`. -/
theorem sphereOrbitMap_eq_north_iff (a b : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereOrbitMap a b x).1 2 = 1 ↔ (⟨x.1 2, x.1 3⟩ : ℂ) = 0 := by
  have h := norm_sq_add_norm_sq x
  change ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 - ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = 1 ↔ _
  rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero]
  constructor <;> intro h' <;> linarith

/-- Value. The south pole is the image of the orbit `u = 0`. -/
theorem sphereOrbitMap_eq_south_iff (a b : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereOrbitMap a b x).1 2 = -1 ↔ (⟨x.1 0, x.1 1⟩ : ℂ) = 0 := by
  have h := norm_sq_add_norm_sq x
  change ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 - ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = -1 ↔ _
  rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero]
  constructor <;> intro h' <;> linarith

/-- Value. The fibre over `(1, 0, 0)` is the torus knot `{(θ ^ a, θ ^ b) / √2 | θ ∈ S¹}`. -/
theorem sphereOrbitMap_eq_iff_torusKnot {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereOrbitMap a b x).1 = !₂[1, 0, 0] ↔
      ∃ θ : Circle, (⟨x.1 0, x.1 1⟩ : ℂ) = (θ ^ a : Circle) * ((√2)⁻¹ : ℝ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (θ ^ b : Circle) * ((√2)⁻¹ : ℝ) := by
  have hs : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  obtain ⟨y, hu, hv⟩ := exists_coord (u := ((√2)⁻¹ : ℝ)) (v := ((√2)⁻¹ : ℝ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hs]
    norm_num)
  have hy : (sphereOrbitMap a b y).1 = !₂[1, 0, 0] := by
    simp only [sphereOrbitMap, hu, hv, orbitPhase_ofReal a b (r := (√2)⁻¹) (s := (√2)⁻¹)
      (by positivity) (by positivity), mul_assoc, ← sq, hs]
    simp
  rw [← hy, Subtype.coe_inj, eq_comm, sphereOrbitMap_eq_iff hab ha hb]
  change (∃ θ : Circle, _ = _ * (⟨y.1 0, y.1 1⟩ : ℂ) ∧ _ = _ * (⟨y.1 2, y.1 3⟩ : ℂ)) ↔ _
  rw [hu, hv]

/-- Link. For the weights `1, 1` the orbit map is the Hopf map. -/
theorem coe_sphereOrbitMap_one_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereOrbitMap 1 1 x).1 = hopfMap !₂[⟨x.1 0, x.1 1⟩, ⟨x.1 2, x.1 3⟩] := by
  have h (u v : ℂ) : orbitPhase 1 1 u v = 2 * (u * conj v) := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [orbitPhase]
    rcases eq_or_ne v 0 with rfl | hv
    · simp [orbitPhase]
    have hu' : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
    have hv' : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    rw [orbitPhase, zpow_one, zpow_neg_one, inv_div, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp
    exact (Complex.mul_conj' v).symm
  simp [sphereOrbitMap, hopfMap, h]

end Published3.Seifert
