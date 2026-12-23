/-
Tests for vortices on the plane.
-/
import Canon.Lemmas.Links3.Gauge.CigarFunctions
import Canon.Lemmas.Links3.Gauge.PlaneVortex
import Canon.Lemmas.Links3.Gauge.PolarVortex
import Canon.Published3.Gauge.LineBundle.Sanity
import Canon.Published3.Gauge.Vortex

/-!
# Tests for vortices on the plane

* Gauge transformations take vortices to vortices.
* On the Euclidean plane there is a smooth vortex with a zero of any order `N` at the origin and no
  other zero; on the cigar `4 / (1 + |z|²) |dz|²` the section `z / √(1 + |z|²)` is one.
* Constant sections with the trivial connection are vortices exactly if their norm is one.
* The zero section is a vortex for a connection of constant curvature.
* The functions `f` and `a` are those of a radially symmetric vortex exactly if `f(r) exp (i N θ)`
  and `d - i a(r) dθ` form a vortex outside the origin with the right limits.
* On the Euclidean plane they exist for every degree and are unique, with `a → N` at infinity.
* The section of a radially symmetric vortex has no zero outside the origin and determines the
  degree.
-/

namespace Published3.Gauge.VortexTest

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I exp)

/-- Gauge transformations take vortices to vortices. -/
theorem isVortexOn_gauge {ρ : ℂ → ℝ} {A : ℂ → ℂ →L[ℝ] ℝ} {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {χ : ℂ → ℝ} (hχ : ContDiffOn ℝ ∞ χ U) (h : IsVortexOn ρ A φ U) :
    IsVortexOn ρ (fun z => A z + fderiv ℝ χ z) (fun z => exp (χ z * I) * φ z) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ χ) U := hχ.fderiv_of_isOpen hU (by simp)
  refine ⟨h.contDiffOn_form.add h1, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hχ).mul contDiffOn_const).cexp.mul
      h.contDiffOn_section
  · have hd := (hχ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hφ := (h.contDiffOn_section.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rw [LineBundleTest.sectionDerivative_gauge hd hφ, LineBundleTest.sectionDerivative_gauge hd hφ]
    linear_combination exp (χ z * I) * h.holomorphic z hz
  · have hA := (h.contDiffOn_form.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have h2 := ((h1.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    have h3 := (((hχ.contDiffAt (hU.mem_nhds hz)).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
      ).isSymmSndFDerivAt (by simp)).eq 1 I
    have h4 : fderiv ℝ (fun w => A w + fderiv ℝ χ w) z = _ :=
      (hA.hasFDerivAt.add h2.hasFDerivAt).fderiv
    have h5 := h.curvature z hz
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, h4, add_apply]
    linarith

/-- Example: on the Euclidean plane there is a vortex with a zero of any order at the origin and no
other zero. -/
theorem exists_isVortexOn_zero (N : ℕ) : ∃ (A : ℂ → ℂ →L[ℝ] ℝ) (g : ℂ → ℝ),
    (∀ z, 0 < g z) ∧ IsVortexOn (fun _ => 1) A (fun z => g z * z ^ N) univ :=
  exists_isVortexOn_univ N

/-- Example: the section `z / √(1 + |z|²)` and the connection `d - i Im (z̄ dz) / (1 + |z|²)` form a
vortex on the cigar, the plane with the metric `4 / (1 + |z|²) |dz|²`. -/
theorem isVortexOn_cigar : IsVortexOn (fun z => 4 / (1 + ‖z‖ ^ 2))
    (fun z => (1 + ‖z‖ ^ 2)⁻¹ • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj z)))
    (fun z => ((√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) * z) univ := by
  have h0 : ∀ σ : ℝ, σ ∈ Ici 0 → 1 + σ ≠ 0 := fun σ hσ =>
    (add_pos_of_pos_of_nonneg one_pos (mem_Ici.1 hσ)).ne'
  have hs : ContDiffOn ℝ ∞ (fun σ : ℝ => 1 + σ) (Ici 0) := contDiffOn_const.add contDiffOn_id
  have hi : ∀ σ ∈ Ici (0 : ℝ), HasDerivAt (fun σ : ℝ => -(1 + σ)⁻¹) ((1 + σ) ^ 2)⁻¹ σ :=
    fun σ hσ => by
      refine ((HasDerivAt.const_add 1 (hasDerivAt_id σ)).inv (h0 σ hσ)).neg.congr_deriv ?_
      simp [neg_div]
  have h := isVortexOn_of_sq (N := 1) (q := fun σ => (1 + σ)⁻¹)
    (v := fun σ => -Real.log (1 + σ)) (u := fun σ => -(1 + σ)⁻¹)
    (hs.log h0).neg (hs.inv h0).neg
    (fun σ hσ => by
      refine (((HasDerivAt.const_add 1 (hasDerivAt_id σ)).log (h0 σ hσ)).neg.congr_deriv ?_
        ).hasDerivWithinAt
      simp)
    (fun σ hσ => by
      rw [(hi σ hσ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 σ hσ), Real.exp_neg,
        Real.exp_log (add_pos_of_pos_of_nonneg one_pos hσ)]
      have := h0 σ hσ
      field_simp
      ring)
  have he : ∀ z : ℂ, Real.exp (-Real.log (1 + ‖z‖ ^ 2) / 2) = (√(1 + ‖z‖ ^ 2))⁻¹ := fun z => by
    rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log (by positivity)]
  simpa only [neg_neg, ← div_eq_mul_inv, pow_one, he] using h

/-- A constant section with the trivial connection is a vortex exactly if its norm is one. -/
theorem isVortexOn_const_iff {c : ℂ} :
    IsVortexOn (fun _ => 1) (fun _ => 0) (fun _ => c) univ ↔ ‖c‖ = 1 := by
  constructor
  · intro h
    have h1 := h.curvature 0 (mem_univ 0)
    simp at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 (by linarith)
  · intro h
    exact ⟨contDiffOn_const, contDiffOn_const, fun z _ => by simp [sectionDerivative],
      fun z _ => by simp [h]⟩

/-- The zero section is a vortex for the connection `d - (i / 4) Im (z̄ dz)`, which has the constant
curvature `1 / 2`. -/
theorem isVortexOn_zero : IsVortexOn (fun _ => 1)
    (fun z => (1 / 4 : ℝ) • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj z)))
    (fun _ => 0) univ := by
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (1 / 4 : ℝ) • (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
    ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
  have hL : ∀ z, fderiv ℝ (fun z => (1 / 4 : ℝ) •
      Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj z))) z = L := fun z => L.fderiv
  refine ⟨L.contDiff.contDiffOn, contDiffOn_const, fun z _ => by simp [sectionDerivative],
    fun z _ => ?_⟩
  rw [hL]
  simp [L]
  norm_num

/-- **Radially symmetric vortices are vortices**: the functions `f` and `a` are those of a radially
symmetric vortex of degree `N` exactly if the section `f(r) exp (i N θ)` and the connection
`d - i a(r) dθ` form a vortex outside the origin, the connection is regular at the origin and the
norm of the section tends to one at infinity. -/
theorem isRadialVortex_iff_isVortexOn {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0)) {N : ℕ}
    {f a : ℝ → ℝ} : IsRadialVortex ρ N f a ↔
      IsVortexOn (fun z => ρ ‖z‖)
        (fun z => a ‖z‖ • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹))
        (fun z => f ‖z‖ * (z / ‖z‖) ^ N) {0}ᶜ ∧
      Tendsto a (𝓝[>] 0) (𝓝 0) ∧ Tendsto f atTop (𝓝 1) := by
  have h := isVortexOn_polar_iff (N := N) (f := f) (a := a) hρ
  exact ⟨fun h1 => ⟨h.2 fun r hr => ⟨h1.hasDerivAt_section r hr, h1.hasDerivAt_form r hr⟩,
    h1.tendsto_zero, h1.tendsto_one⟩, fun h1 => ⟨fun r hr => (h.1 h1.1 r hr).1,
    fun r hr => (h.1 h1.1 r hr).2, h1.2.1, h1.2.2⟩⟩

/-- On the Euclidean plane the functions of a radially symmetric vortex exist for every degree and
are unique; the section has norm at most one and the form tends to the degree at infinity. -/
theorem existsUnique_isRadialVortex_one (N : ℕ) : ∃ f a, IsRadialVortex (fun _ => 1) N f a ∧
    (∀ r, 0 < r → f r ≤ 1) ∧ Tendsto a atTop (𝓝 N) ∧
    ∀ f' a', IsRadialVortex (fun _ => 1) N f' a' → EqOn f' f (Ioi 0) ∧ EqOn a' a (Ioi 0) := by
  obtain ⟨f, a, h, hf, huniq⟩ := existsUnique_isRadialVortex N
  exact ⟨f, a, h, hf, h.tendsto_form (fun _ _ => zero_le_one) hf, huniq⟩

/-- Example: the functions `s / √(1 + s²)` and `N s² / (1 + s²)` with `s = r ^ N`, for the metric
`4 N² s² / (r² (1 + s²)) |dz|²`. -/
theorem isRadialVortex_cigar {N : ℕ} (hN : N ≠ 0) :
    IsRadialVortex (cigarMetric N) N (cigarSection N) (cigarForm N) :=
  ⟨fun _ => hasDerivAt_cigarSection, fun _ => hasDerivAt_cigarForm, tendsto_cigarForm hN,
    tendsto_cigarSection hN⟩

/-- The section of a radially symmetric vortex has no zero outside the origin. -/
theorem isRadialVortex_pos {ρ : ℝ → ℝ} {N : ℕ} {f a : ℝ → ℝ} (h : IsRadialVortex ρ N f a) {r : ℝ}
    (hr : 0 < r) : 0 < f r :=
  h.pos hr

/-- The section of a radially symmetric vortex determines the degree. -/
theorem isRadialVortex_degree_eq {ρ ρ' : ℝ → ℝ} {M N : ℕ} {f a b : ℝ → ℝ}
    (h : IsRadialVortex ρ M f a) (h' : IsRadialVortex ρ' N f b) : M = N := by
  have h1 : ∀ r, 0 < r → (M : ℝ) - a r = N - b r := fun r hr => by
    have h2 := (h.hasDerivAt_section r hr).unique (h'.hasDerivAt_section r hr)
    rw [div_left_inj' hr.ne'] at h2
    exact mul_right_cancel₀ (h.pos hr).ne' h2
  have h3 := tendsto_nhds_unique_of_eventuallyEq (h.tendsto_zero.const_sub (M : ℝ))
    (h'.tendsto_zero.const_sub (N : ℝ)) (eventually_nhdsWithin_of_forall h1)
  simpa using h3

end Published3.Gauge.VortexTest
