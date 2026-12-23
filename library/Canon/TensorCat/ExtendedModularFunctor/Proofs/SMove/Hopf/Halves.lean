/-
The two solid tori of the three-sphere and their common torus.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Square
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Picture

/-!
# The halves of the three-sphere

The cylinder covers the solid torus `|z₁| ≤ |z₂|` and its image under the exchange of the tori
covers the rest; the two meet in the torus `|z₁| = |z₂|`, which in the coordinates of the band is
exchanged by the multiplication by `-I`.

## Main definitions

* `BordismPresentation.ModularFunctor.hopfTorus`: the common torus of the two halves.

## Main results

* `BordismPresentation.ModularFunctor.image_solidPoint_solidCylinder`,
  `solidCylinder_union_swap`: the two halves.
* `BordismPresentation.ModularFunctor.swap_solidPoint_sidePoint`: the exchange in band coordinates.
* `BordismPresentation.ModularFunctor.solidPoint_eq_swap_iff`: the points of both halves.
* `BordismPresentation.ModularFunctor.isLocalDiffeomorphAt_columnPoint`.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function RibbonGraphB
open Metric (sphere)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The squares of the lengths of the two coordinates of a point of the sphere over space. -/
theorem sq_solidPoint (p : ℝ × ℝ × ℝ) :
    (solidPoint p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (solidPoint p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
        ((solidScale p)⁻¹) ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) ∧
      (solidPoint p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (solidPoint p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = ((solidScale p)⁻¹) ^ 2 := by
  simp only [coe_solidPoint, solidDir, PiLp.smul_apply, smul_eq_mul]
  constructor
  · simp
    ring
  · simp
    linear_combination ((solidScale p)⁻¹) ^ 2 * Real.cos_sq_add_sin_sq (solidAngle p)

theorem sinh_bandWidth_mul_bandHeight (s : ℝ) : Real.sinh (bandWidth * bandHeight s) = s := by
  rw [bandHeight, mul_div_cancel₀ _ bandWidth_pos.ne', Real.sinh_arsinh]

theorem bandHeight_sinh (u : ℝ) : bandHeight (Real.sinh (bandWidth * u)) = u := by
  rw [bandHeight, Real.arsinh_sinh, mul_div_cancel_left₀ _ bandWidth_pos.ne']

/-- The height of the cylinder is half a turn. -/
theorem sinh_half_bandWidth : Real.sinh (bandWidth * (1 / 2)) = √3 := by
  rw [← bandHeight_sqrt_three, sinh_bandWidth_mul_bandHeight]

/-- The cylinder covers the solid torus `|z₁| ≤ |z₂|`. -/
theorem image_solidPoint_solidCylinder :
    solidPoint '' solidCylinder = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, (sq_solidPoint p).1, (sq_solidPoint p).2]
    exact mul_le_of_le_one_right (sq_nonneg _) hp.1
  · set a := (x : EuclideanSpace ℝ (Fin 4)) 0
    set b := (x : EuclideanSpace ℝ (Fin 4)) 1
    set c := (x : EuclideanSpace ℝ (Fin 4)) 2 with hc
    set d := (x : EuclideanSpace ℝ (Fin 4)) 3 with hd
    have hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
      rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four] at h
      simpa [a, b, c, d] using h.symm
    have hx' : a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 := hx
    set z : ℂ := ⟨c, d⟩ with hz
    have hn : ‖z‖ ^ 2 = c ^ 2 + d ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hz, Complex.normSq_mk]
      ring
    have hρ : 0 < ‖z‖ := by
      refine norm_pos_iff.2 fun h => ?_
      rw [h, norm_zero] at hn
      nlinarith
    set p : ℝ × ℝ × ℝ := (a / ‖z‖, b / ‖z‖,
      Real.sinh (bandWidth * (Complex.arg z / (2 * Real.pi)))) with hp
    have hscale : solidScale p = ‖z‖⁻¹ := by
      rw [solidScale, hp]
      refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (inv_nonneg.2 hρ.le)).2 ?_
      field_simp
      nlinarith
    have hang : solidAngle p = Complex.arg z := by
      rw [solidAngle, hp, bandHeight_sinh]
      field_simp
    have hne : z ≠ 0 := norm_pos_iff.1 hρ
    refine ⟨p, ⟨?_, ?_⟩, Subtype.ext ?_⟩
    · simp only [hp, div_pow]
      rw [← add_div, div_le_one (by positivity)]
      linarith
    · rw [← sinh_half_bandWidth, hp, Real.abs_sinh, Real.sinh_le_sinh, abs_mul,
        abs_of_pos bandWidth_pos, abs_div, abs_of_pos Real.two_pi_pos]
      refine mul_le_mul_of_nonneg_left ?_ bandWidth_pos.le
      rw [div_le_iff₀ Real.two_pi_pos]
      linarith [Complex.abs_arg_le_pi z]
    · rw [coe_solidPoint, hscale, inv_inv]
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, solidDir, hang]
      fin_cases i
      · simp [hp, a, hρ.ne', mul_div_cancel₀]
      · simp [hp, b, hρ.ne', mul_div_cancel₀]
      · simp [Complex.cos_arg hne]
        exact mul_div_cancel₀ c hρ.ne'
      · simp [Complex.sin_arg]
        exact mul_div_cancel₀ d hρ.ne'

/-- The two halves make up the sphere. -/
theorem solidCylinder_union_swap :
    solidPoint '' solidCylinder ∪
      Manifold.sphereEquiv swapTori '' (solidPoint '' solidCylinder) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rw [image_solidPoint_solidCylinder, Equiv.image_eq_preimage_symm, mem_union, mem_preimage,
    mem_ofPred_eq, mem_ofPred_eq, Manifold.sphereEquiv_symm, Manifold.coe_sphereEquiv]
  refine (le_total _ _).imp_right fun h => ?_
  simpa [swapTori, LinearIsometryEquiv.symm] using h

/-- **The exchange of the halves in band coordinates**: the reciprocal radius and the
multiplication by `-I`. -/
theorem swap_solidPoint_sidePoint {r : ℝ} (hr : 0 < r) (y : ℂ) :
    Manifold.sphereEquiv swapTori (solidPoint (sidePoint r⁻¹ (-Complex.I * y))) =
      solidPoint (sidePoint r y) := by
  have hscale : ∀ (s : ℝ) (w : ℂ), solidScale (sidePoint s w) = √(1 + s ^ 2) := fun s w => by
    rw [solidScale, sidePoint]
    congr 1
    linear_combination s ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * w.im)
  have hang : ∀ (s : ℝ) (w : ℂ), solidAngle (sidePoint s w) = 2 * Real.pi * w.re := fun s w => by
    rw [solidAngle, sidePoint, bandHeight_sinh]
  have hsqrt : (√(1 + r⁻¹ ^ 2))⁻¹ = r * (√(1 + r ^ 2))⁻¹ := by
    rw [show 1 + r⁻¹ ^ 2 = (1 + r ^ 2) / r ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le, inv_div, div_eq_mul_inv]
  refine Subtype.ext ?_
  rw [Manifold.coe_sphereEquiv, coe_solidPoint, coe_solidPoint, map_smul, hscale, hscale, hsqrt]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, swapTori_apply, solidDir, hang]
  fin_cases i <;> simp [sidePoint, Real.cos_neg, Real.sin_neg] <;> field_simp

theorem sidePoint_fst_sq_add (r : ℝ) (y : ℂ) :
    (sidePoint r y).1 ^ 2 + (sidePoint r y).2.1 ^ 2 = r ^ 2 := by
  simp only [sidePoint]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * y.im)

/-- Points at one positive radius agree in the sphere when their coordinates agree on the
torus. -/
theorem solidPoint_sidePoint_eq_iff {r : ℝ} (hr : 0 < r) {y y' : ℂ} :
    solidPoint (sidePoint r y) = solidPoint (sidePoint r y') ↔ torusPoint y = torusPoint y' := by
  rw [solidPoint_eq_iff, torusPoint_eq_iff]
  simp only [sidePoint, bandHeight_sinh, mul_right_inj' hr.ne', neg_inj]
  constructor
  · rintro ⟨h0, h1, n, hn⟩
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h0.symm h1.symm)
    refine ⟨⟨n, by linarith⟩, m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linear_combination hm
  · rintro ⟨⟨n, hn⟩, m, hm⟩
    have h : 2 * Real.pi * y'.im = 2 * Real.pi * y.im + m * (2 * Real.pi) := by
      rw [← hm]
      ring
    rw [h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl, n, by linarith⟩

/-- The common torus of the two halves, in the coordinates of the band. -/
def hopfTorus (q : Manifold.FlatTorus 2) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  solidPoint (sidePoint 1 (centredLift q))

theorem hopfTorus_torusPoint (y : ℂ) : hopfTorus (torusPoint y) = solidPoint (sidePoint 1 y) :=
  (solidPoint_sidePoint_eq_iff one_pos).2 (torusPoint_centredLift _)

theorem contDiff_sidePoint : ContDiff ℝ ∞ fun q : ℂ × ℝ => sidePoint q.2 q.1 := by
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => 2 * Real.pi * q.1.im :=
    contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)
  exact (contDiff_snd.mul him.cos).prodMk
    ((contDiff_snd.mul him.sin).neg.prodMk (contDiff_const.mul hre).sinh)

theorem continuous_hopfTorus : Continuous hopfTorus := by
  have hq : Topology.IsQuotientMap torusPoint := by
    rw [show torusPoint = Manifold.FlatTorus.proj ∘ Surface.CircleDomain.planeEquiv from
      funext torusPoint_eq_proj]
    exact Manifold.FlatTorus.isQuotientMap_proj.comp
      Surface.CircleDomain.planeEquiv.toHomeomorph.isQuotientMap
  rw [hq.continuous_iff, show hopfTorus ∘ torusPoint = fun y => solidPoint (sidePoint 1 y) from
    funext hopfTorus_torusPoint]
  exact contMDiff_solidPoint.continuous.comp
    (contDiff_sidePoint.continuous.comp (continuous_id.prodMk continuous_const))

/-- A point of space on the side of the cylinder has band coordinates. -/
theorem exists_sidePoint_eq {p : ℝ × ℝ × ℝ} (h : p.1 ^ 2 + p.2.1 ^ 2 = 1) :
    ∃ y : ℂ, sidePoint 1 y = p := by
  set z : ℂ := ⟨p.1, -p.2.1⟩ with hz
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, hz, Complex.normSq_mk, Real.sqrt_eq_one]
    linarith
  have hne : z ≠ 0 := norm_pos_iff.1 (hn ▸ one_pos)
  refine ⟨⟨bandHeight p.2.2, Complex.arg z / (2 * Real.pi)⟩, ?_⟩
  simp only [sidePoint, sinh_bandWidth_mul_bandHeight, one_mul,
    mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.cos_arg hne, Complex.sin_arg, hn, div_one]
  simp [hz]

/-- The common torus is where the two coordinates have one length. -/
theorem range_hopfTorus :
    range hopfTorus = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 = (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨q, rfl⟩
    rw [mem_ofPred_eq, hopfTorus, (sq_solidPoint _).1, (sq_solidPoint _).2, sidePoint_fst_sq_add,
      one_pow, mul_one]
  · obtain ⟨p, -, rfl⟩ : x ∈ solidPoint '' solidCylinder := by
      rw [image_solidPoint_solidCylinder]
      exact (mem_ofPred_eq ▸ hx : _ = _).le
    rw [mem_ofPred_eq, (sq_solidPoint p).1, (sq_solidPoint p).2] at hx
    obtain ⟨y, rfl⟩ := exists_sidePoint_eq (mul_left_cancel₀
      (pow_ne_zero 2 (inv_ne_zero (solidScale_pos p).ne')) (hx.trans (mul_one _).symm))
    exact ⟨torusPoint y, hopfTorus_torusPoint y⟩

/-- The exchange turns the common torus by `-I`. -/
theorem swap_hopfTorus (y : ℂ) :
    Manifold.sphereEquiv swapTori (hopfTorus (torusPoint (-Complex.I * y))) =
      hopfTorus (torusPoint y) := by
  rw [hopfTorus_torusPoint, hopfTorus_torusPoint, ← swap_solidPoint_sidePoint one_pos y, inv_one]

/-- **The two halves meet along their sides**, turned by `-I`. -/
theorem solidPoint_eq_swap_iff {p p' : ℝ × ℝ × ℝ} (hp : p ∈ solidCylinder)
    (hp' : p' ∈ solidCylinder) :
    solidPoint p = Manifold.sphereEquiv swapTori (solidPoint p') ↔
      ∃ y, solidPoint p = solidPoint (sidePoint 1 y) ∧
        solidPoint p' = solidPoint (sidePoint 1 (-Complex.I * y)) := by
  constructor
  · intro h
    have h0 : (solidPoint p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (solidPoint p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
        (solidPoint p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
          (solidPoint p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
      have h1 := (image_solidPoint_solidCylinder ▸ mem_image_of_mem solidPoint hp :
        solidPoint p ∈ _)
      have h2 := (image_solidPoint_solidCylinder ▸ mem_image_of_mem solidPoint hp' :
        solidPoint p' ∈ _)
      rw [mem_ofPred_eq] at h1 h2
      refine le_antisymm h1 ?_
      rw [h, Manifold.coe_sphereEquiv, swapTori_apply]
      simpa using h2
    obtain ⟨q, hq⟩ : solidPoint p ∈ range hopfTorus := range_hopfTorus ▸ h0
    refine ⟨centredLift q, hq.symm, (Manifold.sphereEquiv swapTori).injective ?_⟩
    rw [← h, ← hopfTorus_torusPoint, swap_hopfTorus, torusPoint_centredLift, hq]
  · rintro ⟨y, hy, hy'⟩
    rw [hy, hy', ← hopfTorus_torusPoint, ← hopfTorus_torusPoint, swap_hopfTorus]

theorem finrank_complex_prod_real : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
  simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- A map from `ℂ × ℝ` to space, smooth near a point and with injective derivative there,
followed by the map to the sphere is a local diffeomorphism at the point. -/
theorem isLocalDiffeomorphAt_solidPoint_comp {g : ℂ × ℝ → ℝ × ℝ × ℝ} {x : ℂ × ℝ}
    (hg : ∀ᶠ q in nhds x, ContDiffAt ℝ ∞ g q) (hinj : Injective (fderiv ℝ g x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun q => solidPoint (g q)) x := by
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g x) := by
    rw [mfderiv_eq_fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      finrank_complex_prod_real).1 hinj⟩
  exact IsLocalDiffeomorphAt.comp (hg := isLocalDiffeomorphAt_solidPoint (g x))
    (hf := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hg.mono fun _ h => h.contMDiffAt) hbij)

/-- The coordinate of a point of a face over a small displacement from the lower limit point. -/
def faceValue (w : ℂ) : ℂ :=
  facePlace (bandMap (bandZero + seamReflection w / 2))

theorem bandMap_bandZero_add (v : ℂ) :
    bandMap (bandZero + v) = v / (v - (bandPole - bandZero : ℝ)) := by
  rw [bandMap, bandZero, bandPole]
  congr 1 <;> push_cast <;> ring

/-- The band map is the open disc near the lower limit point. -/
theorem norm_bandMap_lt {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    ‖bandMap (bandZero + seamReflection w / 2)‖ < 1 := by
  have hv : ‖seamReflection w / 2‖ < 1 / 8 := by
    rw [norm_div, seamReflection, norm_neg, Complex.norm_conj, Complex.norm_ofNat]
    linarith
  have hD : (8 / 5 : ℝ) < bandPole - bandZero := by
    rw [bandPole, bandZero]
    linarith [limitOffset_mem.1]
  set v := seamReflection w / 2
  have h : bandPole - bandZero - ‖v‖ ≤ ‖v - ((bandPole - bandZero : ℝ) : ℂ)‖ := by
    have := norm_sub_norm_le ((bandPole - bandZero : ℝ) : ℂ) v
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev] at this
    exact this
  rw [bandMap_bandZero_add, norm_div, div_lt_one (by linarith)]
  linarith

theorem contDiffAt_facePlace {m : ℂ} (hm : ‖m‖ < 1) : ContDiffAt ℝ ∞ facePlace m := by
  have hk : ContDiffAt ℝ ∞ (fun z : ℂ => 2 * √3 / (1 - Complex.normSq z)) m := by
    refine contDiffAt_const.div (contDiffAt_const.sub ?_) ?_
    · rw [show (Complex.normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 from
        funext Complex.normSq_eq_norm_sq]
      exact (contDiff_norm_sq ℝ).contDiffAt
    · rw [sub_ne_zero, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg m]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp m hk).mul
    Complex.conjCLE.contDiff.contDiffAt

theorem contDiffAt_faceValue {w : ℂ} (hw : ‖w‖ < 1 / 4) : ContDiffAt ℝ ∞ faceValue w := by
  refine (contDiffAt_facePlace (norm_bandMap_lt hw)).comp
    (f := fun z => bandMap (bandZero + seamReflection z / 2)) w ?_
  have hw1 := norm_bandMap_lt hw
  simp only [bandMap_bandZero_add, seamReflection] at hw1 ⊢
  have hv : ContDiffAt ℝ ∞ (fun z : ℂ => -conj z / 2) w :=
    (Complex.conjCLE.contDiff.neg.div_const 2).contDiffAt
  simp only [div_eq_mul_inv] at hv ⊢
  refine hv.mul ((hv.sub contDiffAt_const).inv fun h => ?_)
  have hD : (8 / 5 : ℝ) < bandPole - bandZero := by
    rw [bandPole, bandZero]
    linarith [limitOffset_mem.1]
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
  simp at h1
  linarith

/-- The radial part of a face has injective derivative in the disc. -/
theorem injective_fderiv_facePlace {m : ℂ} (hm : ‖m‖ < 1) :
    Injective (fderiv ℝ facePlace m) := by
  have hne : 1 - Complex.normSq m ≠ 0 := by
    rw [sub_ne_zero, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg m]
  have hsq : HasFDerivAt (fun z : ℂ => 1 - Complex.normSq z)
      (-((2 * m.re) • Complex.reCLM + (2 * m.im) • Complex.imCLM)) m := by
    have h := ((Complex.reCLM.hasFDerivAt (x := m)).mul Complex.reCLM.hasFDerivAt).add
      ((Complex.imCLM.hasFDerivAt (x := m)).mul Complex.imCLM.hasFDerivAt)
    refine (h.congr_fderiv ?_).const_sub (1 : ℝ) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [Complex.normSq_apply])
    ext
    simp
    ring
  have h : HasFDerivAt facePlace _ m :=
    ((Complex.ofRealCLM.hasFDerivAt.comp m
      (((hasDerivAt_inv hne).comp_hasFDerivAt m hsq).const_mul (2 * √3))).mul
        Complex.conjCLE.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [facePlace, div_eq_mul_inv])
  rw [h.fderiv, injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨K, L, hK, hL, hzero⟩ : ∃ K L : ℝ, K * (1 - Complex.normSq m) = 2 * √3 ∧
      L * (1 - Complex.normSq m) ^ 2 = 4 * √3 * (m.re * a.re + m.im * a.im) ∧
      (K : ℂ) * conj a + conj m * (L : ℂ) = 0 := by
    refine ⟨2 * √3 * (1 - Complex.normSq m)⁻¹, _, ?_, ?_, ha⟩
    · field_simp
    · simp
      field_simp
      ring
  have hre := congrArg Complex.re hzero
  have him := congrArg Complex.im hzero
  simp at hre him
  have hN := Complex.normSq_apply m
  have hpos : 0 < 1 + Complex.normSq m := by
    linarith [Complex.normSq_nonneg m]
  have hk : 2 * √3 ≠ 0 := by positivity
  have hdot : m.re * a.re + m.im * a.im = 0 := by
    have h2 : 2 * √3 * (1 + Complex.normSq m) * (m.re * a.re + m.im * a.im) = 0 := by
      linear_combination (1 - Complex.normSq m) ^ 2 * (m.re * hre - m.im * him) -
        (m.re * a.re + m.im * a.im) * (1 - Complex.normSq m) * hK - Complex.normSq m * hL +
        L * (1 - Complex.normSq m) ^ 2 * hN
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hk hpos.ne')
  have hL0 : L = 0 := by simpa [hdot, hne] using hL
  have hK0 : K ≠ 0 := fun h0 => hk (by simpa [h0] using hK.symm)
  rw [hL0] at hre him
  simp [hK0] at hre him
  exact Complex.ext hre him

theorem injective_fderiv_faceValue {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    Injective (fderiv ℝ faceValue w) := by
  set D : ℂ := ((bandPole - bandZero : ℝ) : ℂ) with hD'
  have hD : (8 / 5 : ℝ) < bandPole - bandZero := by
    rw [bandPole, bandZero]
    linarith [limitOffset_mem.1]
  set v := seamReflection w / 2 with hv'
  have hv : ‖v‖ < 1 / 8 := by
    rw [hv', norm_div, seamReflection, norm_neg, Complex.norm_conj, Complex.norm_ofNat]
    linarith
  have hvD : v - D ≠ 0 := fun h => by
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [hD', Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    linarith
  have hD0 : D ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith : bandPole - bandZero ≠ 0)
  let L : ℂ →L[ℝ] ℂ := -((2 : ℝ)⁻¹ • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  have hL : HasFDerivAt (fun z : ℂ => seamReflection z / 2) L w := by
    refine L.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [L, seamReflection]
    ring
  have hM : HasDerivAt (fun u : ℂ => u / (u - D)) (-D / (v - D) ^ 2) v := by
    refine ((hasDerivAt_id' v).div ((hasDerivAt_id' v).sub_const D) hvD).congr_deriv ?_
    ring
  have hmid : HasFDerivAt (fun z : ℂ => bandMap (bandZero + seamReflection z / 2))
      (((ContinuousLinearMap.toSpanSingleton ℂ (-D / (v - D) ^ 2)).restrictScalars ℝ).comp L)
      w := by
    refine ((hM.hasFDerivAt.restrictScalars ℝ).comp w hL).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => bandMap_bandZero_add _)
  have h : HasFDerivAt faceValue _ w :=
    ((contDiffAt_facePlace (norm_bandMap_lt hw)).differentiableAt (by simp)).hasFDerivAt.comp w hmid
  rw [h.fderiv, ContinuousLinearMap.coe_comp]
  refine (injective_fderiv_facePlace (norm_bandMap_lt hw)).comp
    ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
  simpa [L, hD0, hvD, div_eq_zero_iff] using ha

/-- The height of the column. -/
theorem hasDerivAt_columnHeight (u : ℝ) :
    HasDerivAt (fun t => Real.sinh (bandWidth / 2 * (1 - (1 - t) / 64)))
      (Real.cosh (bandWidth / 2 * (1 - (1 - u) / 64)) * (bandWidth / 2 * (1 / 64))) u := by
  refine (((((hasDerivAt_id' u).const_sub 1).div_const 64).const_sub 1).const_mul
    (bandWidth / 2)).sinh.congr_deriv ?_
  ring

/-- The column about the arc of the first handle is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_columnPoint {w : ℂ} (hw : ‖w‖ < 1 / 4) (u : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ columnPoint (w, u) := by
  have hH : ContDiff ℝ ∞ fun t : ℝ => Real.sinh (bandWidth / 2 * (1 - (1 - t) / 64)) :=
    (contDiff_const.mul
      (contDiff_const.sub ((contDiff_const.sub contDiff_id).div_const 64))).sinh
  refine isLocalDiffeomorphAt_solidPoint_comp (g := fun q : ℂ × ℝ =>
    ((faceValue q.1).re, (faceValue q.1).im,
      Real.sinh (bandWidth / 2 * (1 - (1 - q.2) / 64)))) ?_ ?_
  · have hnhds : {q : ℂ × ℝ | ‖q.1‖ < 1 / 4} ∈ nhds (w, u) :=
      (isOpen_lt continuous_fst.norm continuous_const).mem_nhds hw
    filter_upwards [hnhds] with q hq
    have hf := (contDiffAt_faceValue hq).comp q contDiffAt_fst
    exact (Complex.reCLM.contDiff.contDiffAt.comp q hf).prodMk
      ((Complex.imCLM.contDiff.contDiffAt.comp q hf).prodMk
        (hH.contDiffAt.comp q contDiffAt_snd))
  · have hf : HasFDerivAt (fun q : ℂ × ℝ => faceValue q.1)
        ((fderiv ℝ faceValue w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (w, u) :=
      ((contDiffAt_faceValue hw).differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun q : ℂ × ℝ => q.1) (w, u) hasFDerivAt_fst
    have hre : HasFDerivAt (fun q : ℂ × ℝ => (faceValue q.1).re) _ (w, u) :=
      Complex.reCLM.hasFDerivAt.comp (w, u) hf
    have him : HasFDerivAt (fun q : ℂ × ℝ => (faceValue q.1).im) _ (w, u) :=
      Complex.imCLM.hasFDerivAt.comp (w, u) hf
    have hsn : HasFDerivAt (fun q : ℂ × ℝ => Real.sinh (bandWidth / 2 * (1 - (1 - q.2) / 64))) _
        (w, u) :=
      (hasDerivAt_columnHeight u).comp_hasFDerivAt (f := fun q : ℂ × ℝ => q.2) (w, u)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, u)))
    have h := hre.prodMk (him.prodMk hsn)
    rw [HasFDerivAt.fderiv (f := fun q : ℂ × ℝ => ((faceValue q.1).re, (faceValue q.1).im,
      Real.sinh (bandWidth / 2 * (1 - (1 - q.2) / 64)))) h, injective_iff_map_eq_zero]
    rintro ⟨a, t⟩ ha
    simp [Prod.ext_iff, bandWidth_pos.ne', (Real.cosh_pos _).ne'] at ha
    exact Prod.ext ((injective_iff_map_eq_zero _).1 (injective_fderiv_faceValue hw) a
      (Complex.ext ha.1 ha.2.1)) ha.2.2

end BordismPresentation.ModularFunctor

end
