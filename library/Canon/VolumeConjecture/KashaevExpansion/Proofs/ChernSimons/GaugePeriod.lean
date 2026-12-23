/-
The integral of the Chern–Simons density of a map that the group moves up to sign.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Degree
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SphereDegree

/-!
# The periods of the Chern–Simons integral

A map `f` of hyperbolic space to `SL(2, ℂ)` that the group moves up to sign and that is triangular
off the translates of a compact set is `u b` with `u` special unitary and `b` triangular with
real diagonal.  The density of `b` is zero, the real part of the mixed form of `u` and `b`
vanishes where `f` is triangular, and the density of `u` is minus twice the pullback of the volume
form of the sphere, so the real part of the integral of the density of `f` over a fundamental domain
is
an integer multiple of `π²`.

## Main definitions

* `VolumeConjecture.Expansion.columnPoint f`: the normalised first column.
* `VolumeConjecture.Expansion.unitaryPart f`, `VolumeConjecture.Expansion.triangularPart f`.

## Main results

* `VolumeConjecture.Expansion.exists_int_of_periodic`
-/

noncomputable section

open MeasureTheory Set Filter Topology Matrix ContinuousAlternatingMap
open scoped RealInnerProductSpace Real MatrixGroups

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsUnfolding tangentBasis)

/-- The normalised first column of a map, as a point of the three-sphere. -/
def columnPoint (f : UpperHalfSpace → SL(2, ℂ)) (y : ℂ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ‖Canon.firstColumnVector (of (gaugeEntries f y))‖⁻¹ •
    Canon.firstColumnVector (of (gaugeEntries f y))

/-- The first column of a map of determinant one is not zero. -/
theorem firstColumn_ne_zero (f : UpperHalfSpace → SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    Canon.firstColumnVector (of (gaugeEntries f y)) ≠ 0 := fun h0 => by
  have hi := fun i : Fin 4 => congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u i) h0
  have e : ∀ i, gaugeEntries f y i 0 = 0 := fun i => by
    have := hi 0; have := hi 1; have := hi 2; have := hi 3
    fin_cases i <;> simp_all [Canon.firstColumnVector, Complex.ext_iff]
  have hd := congrArg Matrix.det (adjugate_gaugeEntries_mul f hy).2.1
  simp [Matrix.det_mul, Matrix.det_fin_two, e 0, e 1] at hd

/-- The normalised first column is a unit vector. -/
theorem norm_columnPoint (f : UpperHalfSpace → SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    ‖columnPoint f y‖ = 1 := by
  rw [columnPoint, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (firstColumn_ne_zero f hy))]

/-- The special unitary factor of a map. -/
def unitaryPart (f : UpperHalfSpace → SL(2, ℂ)) (p : UpperHalfSpace) : SL(2, ℂ) :=
  ⟨Canon.suTwoOfVector (columnPoint f (coords p)),
    (mem_specialUnitaryGroup_iff.1 (Canon.suTwoOfVector_mem
      (mem_sphere_zero_iff_norm.2 (norm_columnPoint f p.t_pos)))).2⟩

/-- The triangular factor of a map. -/
def triangularPart (f : UpperHalfSpace → SL(2, ℂ)) (p : UpperHalfSpace) : SL(2, ℂ) :=
  (unitaryPart f p)⁻¹ * f p

/-- The special unitary matrix of a vector, on entries, as a linear map. -/
def suTwoEntries : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => of.symm (Canon.suTwoOfVector v)
      map_add' := fun v w => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Canon.suTwoOfVector] <;> ring
      map_smul' := fun r v => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Canon.suTwoOfVector] <;> ring }

/-- The entries of the unitary factor. -/
theorem gaugeEntries_unitaryPart (f : UpperHalfSpace → SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    gaugeEntries (unitaryPart f) y = suTwoEntries (columnPoint f y) := by
  rw [gaugeEntries, dif_pos hy]
  rfl

/-- The triangular factor is triangular with real diagonal. -/
theorem triangularPart_entries (f : UpperHalfSpace → SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    gaugeEntries (triangularPart f) y 1 0 = 0 ∧ (gaugeEntries (triangularPart f) y 0 0).im = 0 ∧
      (gaugeEntries (triangularPart f) y 1 1).im = 0 := by
  set p := UpperHalfSpace.mk y.1 y.2 hy
  rw [gaugeEntries, dif_pos hy]
  have hU : (unitaryPart f p : Matrix (Fin 2) (Fin 2) ℂ) =
      Canon.suTwoOfVector (columnPoint f y) := rfl
  have hf : ∀ i, f p i 0 = gaugeEntries f y i 0 := fun i => by rw [gaugeEntries, dif_pos hy]
  have h10 : (triangularPart f p : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    simp [triangularPart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hU, hf,
      columnPoint, Canon.suTwoOfVector, Canon.firstColumnVector, Complex.ext_iff]
    constructor <;> ring
  have h00 : ((triangularPart f p : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = 0 := by
    simp [triangularPart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hU, hf,
      columnPoint, Canon.suTwoOfVector, Canon.firstColumnVector]
    ring
  have hdet := (triangularPart f p).det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  refine ⟨h10, h00, ?_⟩
  rw [eq_inv_of_mul_eq_one_right hdet, Complex.inv_im, h00, neg_zero, zero_div]

variable {f : UpperHalfSpace → SL(2, ℂ)}

/-- The normalised first column of a map of class two is of class two. -/
theorem contDiffOn_columnPoint (hf : ContDiffOn ℝ 2 (gaugeEntries f) {y | 0 < y.2}) :
    ContDiffOn ℝ 2 (columnPoint f) {y | 0 < y.2} := by
  have he := fun i j => contDiffOn_pi.1 (contDiffOn_pi.1 hf i) j
  have hc : ContDiffOn ℝ 2 (fun y => Canon.firstColumnVector (of (gaugeEntries f y)))
      {y | 0 < y.2} := by
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    exacts [Complex.reCLM.contDiff.comp_contDiffOn (he 0 0),
      Complex.imCLM.contDiff.comp_contDiffOn (he 0 0),
      Complex.reCLM.contDiff.comp_contDiffOn (he 1 0),
      Complex.imCLM.contDiff.comp_contDiffOn (he 1 0)]
  exact ((hc.norm ℝ fun y hy => firstColumn_ne_zero f hy).inv
    fun y hy => norm_ne_zero_iff.2 (firstColumn_ne_zero f hy)).smul hc

/-- The unitary factor is of class two. -/
theorem contDiffOn_unitaryPart (hf : ContDiffOn ℝ 2 (gaugeEntries f) {y | 0 < y.2}) :
    ContDiffOn ℝ 2 (gaugeEntries (unitaryPart f)) {y | 0 < y.2} :=
  (suTwoEntries.contDiff.comp_contDiffOn (contDiffOn_columnPoint hf)).congr
    fun _ hy => gaugeEntries_unitaryPart f hy

/-- The triangular factor is of class two. -/
theorem contDiffOn_triangularPart (hf : ContDiffOn ℝ 2 (gaugeEntries f) {y | 0 < y.2}) :
    ContDiffOn ℝ 2 (gaugeEntries (triangularPart f)) {y | 0 < y.2} := by
  refine ((mulEntries.contDiff.comp_contDiffOn (adjugateEntries.contDiff.comp_contDiffOn
    (contDiffOn_unitaryPart hf))).clm_apply hf).congr fun y hy => ?_
  show gaugeEntries (triangularPart f) y = of.symm
    ((of (gaugeEntries (unitaryPart f) y)).adjugate * of (gaugeEntries f y))
  funext i j
  simp only [gaugeEntries, dif_pos (show 0 < y.2 from hy), triangularPart]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  rfl

/-- The forms of the unitary factor: the density is minus twice the pullback, the
diagonal is imaginary, and the lower left entry is the one of the column. -/
theorem unitaryPart_forms (hf : ContDiffOn ℝ 2 (gaugeEntries f) {y | 0 < y.2}) {y : ℂ × ℝ}
    (hy : 0 < y.2) :
    chernSimonsDensity (unitaryPart f) y = ((-2 * sphereDensity (columnPoint f) y : ℝ) : ℂ) ∧
      ∀ v, (leftForm (unitaryPart f) y v 0 0).re = 0 ∧ (leftForm (unitaryPart f) y v 1 1).re = 0 ∧
        leftForm (unitaryPart f) y v 1 0 =
          (Canon.suTwoOfVector (columnPoint f y)).adjugate 1 0 *
              Canon.suTwoOfVector (fderiv ℝ (columnPoint f) y v) 0 0 +
            (Canon.suTwoOfVector (columnPoint f y)).adjugate 1 1 *
              Canon.suTwoOfVector (fderiv ℝ (columnPoint f) y v) 1 0 := by
  set c := columnPoint f y
  have hmem : y ∈ {y : ℂ × ℝ | 0 < y.2} := hy
  have hd : DifferentiableAt ℝ (columnPoint f) y :=
    ((contDiffOn_columnPoint hf).contDiffAt (isOpen_upperHalf.mem_nhds hmem)).differentiableAt
      two_ne_zero
  have hD : fderiv ℝ (gaugeEntries (unitaryPart f)) y =
      suTwoEntries.comp (fderiv ℝ (columnPoint f) y) :=
    ((suTwoEntries.hasFDerivAt.comp y hd.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_upperHalf.mem_nhds hmem)
        fun z hz => gaugeEntries_unitaryPart f hz)).fderiv
  have hA : ∀ v, leftForm (unitaryPart f) y v =
      (Canon.suTwoOfVector c).adjugate * Canon.suTwoOfVector (fderiv ℝ (columnPoint f) y v) :=
    fun v => by rw [leftForm, hD, gaugeEntries_unitaryPart f hy]; rfl
  have h1 : ∀ᶠ z in 𝓝 y, ‖columnPoint f z‖ = 1 :=
    eventually_of_mem (isOpen_upperHalf.mem_nhds hmem) fun z hz => norm_columnPoint f hz
  have hc : c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3 = 1 := by
    linarith [Canon.sum_sq_eq_one (mem_sphere_zero_iff_norm.2 (norm_columnPoint f hy)),
      sq (c 0), sq (c 1), sq (c 2), sq (c 3)]
  refine ⟨?_, fun v => ⟨?_, ?_, ?_⟩⟩
  · rw [chernSimonsDensity_eq_tripleTrace _ hy, hA, hA, hA, sphereDensity]
    set a := fderiv ℝ (columnPoint f) y (1, 0)
    set b := fderiv ℝ (columnPoint f) y (Complex.I, 0)
    set e := fderiv ℝ (columnPoint f) y (0, 1)
    have key : -(1 / 2 : ℂ) * tripleTrace ((Canon.suTwoOfVector c).adjugate * Canon.suTwoOfVector a)
        ((Canon.suTwoOfVector c).adjugate * Canon.suTwoOfVector b)
        ((Canon.suTwoOfVector c).adjugate * Canon.suTwoOfVector e) =
        ((-2 * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3) * wedgeFour c a b e : ℝ) : ℂ) := by
      simp [tripleTrace, Matrix.trace_fin_two, Matrix.adjugate_fin_two, Canon.suTwoOfVector,
        wedgeFour, wedgePlucker, Complex.ext_iff]
      constructor <;> ring
    rw [key, hc, mul_one]
  · have h := inner_fderiv_eq_zero hd h1 v
    simp [PiLp.inner_apply, Fin.sum_univ_four] at h
    simp [hA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Canon.suTwoOfVector]
    linarith
  · have h := inner_fderiv_eq_zero hd h1 v
    simp [PiLp.inner_apply, Fin.sum_univ_four] at h
    simp [hA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Canon.suTwoOfVector]
    linarith
  · rw [hA, Matrix.mul_apply, Fin.sum_univ_two]

/-- A linear function that vanishes on the entries near a point vanishes on their derivative. -/
theorem clm_fderiv_eq_zero {g : UpperHalfSpace → SL(2, ℂ)} {y : ℂ × ℝ}
    (hg : DifferentiableAt ℝ (gaugeEntries g) y) (L : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ)
    (h : ∀ᶠ z in 𝓝 y, L (gaugeEntries g z) = 0) (v : ℂ × ℝ) :
    L (fderiv ℝ (gaugeEntries g) y v) = 0 := by
  have e := (L.hasFDerivAt.comp y hg.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq h)
  simpa using DFunLike.congr_fun e v

/-- The derivative of the triangular factor times its inverse is triangular with real diagonal. -/
theorem rightForm_triangularPart (hf : ContDiffOn ℝ 2 (gaugeEntries f) {y | 0 < y.2}) {y : ℂ × ℝ}
    (hy : 0 < y.2) (v : ℂ × ℝ) :
    rightForm (triangularPart f) y v 1 0 = 0 ∧
      (rightForm (triangularPart f) y v 0 0).im = 0 ∧
      (rightForm (triangularPart f) y v 1 1).im = 0 := by
  have hmem : y ∈ {y : ℂ × ℝ | 0 < y.2} := hy
  have hd := ((contDiffOn_triangularPart hf).contDiffAt
    (isOpen_upperHalf.mem_nhds hmem)).differentiableAt two_ne_zero
  have hev : ∀ᶠ z in 𝓝 y, 0 < z.2 :=
    eventually_of_mem (isOpen_upperHalf.mem_nhds hmem) fun z hz => hz
  let entry : Fin 2 → Fin 2 → (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ := fun i j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)
  let imag : Fin 2 → Fin 2 → (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ := fun i j =>
    Complex.ofRealCLM.comp (Complex.imCLM.comp (entry i j))
  have d10 : fderiv ℝ (gaugeEntries (triangularPart f)) y v 1 0 = 0 :=
    clm_fderiv_eq_zero hd (entry 1 0) (hev.mono fun z hz => (triangularPart_entries f hz).1) v
  have d00 : (fderiv ℝ (gaugeEntries (triangularPart f)) y v 0 0).im = 0 := by
    simpa [imag, entry] using clm_fderiv_eq_zero hd (imag 0 0)
      (hev.mono fun z hz => by simp [imag, entry, (triangularPart_entries f hz).2.1]) v
  have d11 : (fderiv ℝ (gaugeEntries (triangularPart f)) y v 1 1).im = 0 := by
    simpa [imag, entry] using clm_fderiv_eq_zero hd (imag 1 1)
      (hev.mono fun z hz => by simp [imag, entry, (triangularPart_entries f hz).2.2]) v
  obtain ⟨b10, b00, b11⟩ := triangularPart_entries f hy
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [rightForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, d10, d00, d11,
      b10, b00, b11]

/-- Taking the real part of the values of 2-forms. -/
def realPartCLM : ((ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (ℂ × ℝ) ℂ ℂ (Fin 2)
    (Complex.ofRealCLM.comp Complex.reCLM)

/-- The real part of a 2-form, with complex values. -/
def realPartForm (η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) (y : ℂ × ℝ) :
    (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ :=
  realPartCLM (η y)

/-- The real part of a 2-form on two vectors. -/
theorem realPartCLM_apply (ζ : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) (w : Fin 2 → ℂ × ℝ) :
    realPartCLM ζ w = ((ζ w).re : ℂ) :=
  rfl

/-- The differential of the real part is the real part of the differential. -/
theorem extDeriv_realPartForm {η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ} {y : ℂ × ℝ}
    (hη : DifferentiableAt ℝ η y) :
    extDeriv (realPartForm η) y tangentBasis = ((extDeriv η y tangentBasis).re : ℂ) := by
  have hr : HasFDerivAt (realPartForm η) (realPartCLM.comp (fderiv ℝ η y)) y :=
    realPartCLM.hasFDerivAt.comp y hη.hasFDerivAt
  simp only [extDeriv, hr.fderiv, alternatizeUncurryFin_apply, Complex.re_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> simp [h, realPartCLM_apply]

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {U K F : Set UpperHalfSpace}

/-- The group moves the factors of a map that it moves up to sign in the same way. -/
theorem parts_smul (hper : ∀ (γ : Γ) p, f (γ • p) = f p ∨ f (γ • p) = -f p) (γ : Γ)
    (p : UpperHalfSpace) :
    (columnPoint f (coords (γ • p)) = columnPoint f (coords p) ∨
      columnPoint f (coords (γ • p)) = -columnPoint f (coords p)) ∧
    (unitaryPart f (γ • p) = unitaryPart f p ∨ unitaryPart f (γ • p) = -unitaryPart f p) ∧
      triangularPart f (γ • p) = triangularPart f p := by
  rcases hper γ p with e | e
  · have hE : gaugeEntries f (coords (γ • p)) = gaugeEntries f (coords p) := by
      rw [gaugeEntries_coords, gaugeEntries_coords, e]
    have hc : columnPoint f (coords (γ • p)) = columnPoint f (coords p) := by
      rw [columnPoint, columnPoint, hE]
    have hu : unitaryPart f (γ • p) = unitaryPart f p := Subtype.ext (by
      show Canon.suTwoOfVector _ = Canon.suTwoOfVector _
      rw [hc])
    exact ⟨Or.inl hc, Or.inl hu, by rw [triangularPart, triangularPart, hu, e]⟩
  · have hE : gaugeEntries f (coords (γ • p)) = -gaugeEntries f (coords p) := by
      rw [gaugeEntries_coords, gaugeEntries_coords, e]
      funext i j
      simp
    have hv : Canon.firstColumnVector (of (-gaugeEntries f (coords p))) =
        -Canon.firstColumnVector (of (gaugeEntries f (coords p))) := by
      ext i
      fin_cases i <;> simp [Canon.firstColumnVector]
    have hc : columnPoint f (coords (γ • p)) = -columnPoint f (coords p) := by
      rw [columnPoint, columnPoint, hE, hv, norm_neg, smul_neg]
    have hu : unitaryPart f (γ • p) = -unitaryPart f p := Subtype.ext (by
      show Canon.suTwoOfVector _ = _
      rw [hc, Matrix.SpecialLinearGroup.coe_neg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unitaryPart, Canon.suTwoOfVector] <;> ring)
    exact ⟨Or.inr hc, Or.inr hu, by
      rw [triangularPart, triangularPart, hu, e]; ext i j; simp [Matrix.mul_apply]⟩

/-- **The periods**: for a map that the group moves up to sign and that is triangular off the
translates of a compact set, the real part of the integral of the Chern–Simons density over a
fundamental domain is an integer multiple of `π²`. -/
theorem exists_int_of_periodic (hu : IsUnfolding Γ U) (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ)
    (hF : IsFundamentalDomain Γ F volume) (hf : ContDiffOn ℝ 2 (gaugeEntries f) {y | 0 < y.2})
    (hper : ∀ (γ : Γ) p, f (γ • p) = f p ∨ f (γ • p) = -f p) (hK : IsCompact K)
    (htri : ∀ p, (∀ γ : Γ, γ • p ∉ K) → (f p : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ∃ k : ℤ, (∫ p in F, hyperbolicDensity (chernSimonsDensity f) p).re = k * π ^ 2 := by
  have := hu.countable
  have hs : SphereMap Γ K (columnPoint f) :=
    { contDiffOn := contDiffOn_columnPoint hf
      norm_eq := fun y hy => norm_columnPoint f hy
      eq_or_eq_neg := fun γ p => (parts_smul hper γ p).1
      mem_circle := fun p hp => by
        have h : gaugeEntries f (coords p) 1 0 = 0 := by rw [gaugeEntries_coords]; exact htri p hp
        simp [columnPoint, Canon.firstColumnVector, h] }
  set g := unitaryPart f
  set b := triangularPart f
  have hg := contDiffOn_unitaryPart hf
  have hb := contDiffOn_triangularPart hf
  set η := mixedTwoForm g b
  have hd : ContDiffOn ℝ 1 η {y | 0 < y.2} := contDiffOn_mixedTwoForm hg hb
  have hηinv : IsInvariantForm Γ η := by
    refine isInvariantForm_mixedTwoForm (hg.of_le one_le_two) (hb.of_le one_le_two)
      (fun γ p => ?_) fun γ p => Or.inl (parts_smul hper γ p).2.2
    obtain ⟨a, ha⟩ := hor γ γ.2
    obtain ⟨c, -, hev⟩ := exists_sign_eventually_eq hg.continuousOn γ.1 p
      fun q => (parts_smul hper γ q).2.1
    exact ⟨a, c, ha, by rw [ha]; exact hev⟩
  have hrinv : IsInvariantForm Γ (realPartForm η) := fun γ p => by
    refine ContinuousAlternatingMap.ext fun w => ?_
    have h := congrArg (fun x : ℂ => ((x.re : ℝ) : ℂ)) (DFunLike.congr_fun (hηinv γ p) w)
    simpa [realPartForm, realPartCLM_apply] using h
  have hrd : ContDiffOn ℝ 1 (realPartForm η) {y | 0 < y.2} :=
    realPartCLM.contDiff.comp_contDiffOn hd
  have hmem : ∀ p : UpperHalfSpace, coords p ∈ {y : ℂ × ℝ | 0 < y.2} := fun p => p.t_pos
  have hrsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → realPartForm η (coords p) = 0 := fun p hp => by
    have hev := hs.eventually_mem_circle hu hK hp
    have hd2 : ∀ v, fderiv ℝ (columnPoint f) (coords p) v 2 = 0 ∧
        fderiv ℝ (columnPoint f) (coords p) v 3 = 0 := fun v => by
      have key : ∀ i : Fin 4, (∀ᶠ y in 𝓝 (coords p), columnPoint f y i = 0) →
          fderiv ℝ (columnPoint f) (coords p) v i = 0 := fun i hi => by
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (coords p)
          (hs.differentiableAt p).hasFDerivAt).unique
          ((hasFDerivAt_const (0 : ℝ) (coords p)).congr_of_eventuallyEq hi)
        simpa using DFunLike.congr_fun h1 v
      exact ⟨key 2 (hev.mono fun _ h => h.1), key 3 (hev.mono fun _ h => h.2)⟩
    have hA : ∀ v, leftForm g (coords p) v 1 0 = 0 := fun v => by
      rw [((unitaryPart_forms hf (hmem p)).2 v).2.2]
      simp [Matrix.adjugate_fin_two, Canon.suTwoOfVector, hd2, hev.self_of_nhds]
    refine ContinuousAlternatingMap.ext fun w => ?_
    obtain ⟨a0, a1, -⟩ := (unitaryPart_forms hf (hmem p)).2 (w 0)
    obtain ⟨c0, c1, -⟩ := (unitaryPart_forms hf (hmem p)).2 (w 1)
    obtain ⟨x0, y0, z0⟩ := rightForm_triangularPart hf (hmem p) (w 0)
    obtain ⟨x1, y1, z1⟩ := rightForm_triangularPart hf (hmem p) (w 1)
    simp [realPartForm, realPartCLM_apply, η, mixedTwoForm_apply, mixedForm, Matrix.trace_fin_two,
      Matrix.mul_apply,
      Fin.sum_univ_two, hA, g, b, a0, a1, c0, c1, x0, y0, z0, x1, y1, z1]
  -- the pointwise decomposition
  set E := hyperbolicDensity fun y => extDeriv η y tangentBasis
  set D := hyperbolicDensity (sphereDensity (columnPoint f))
  have hpt : ∀ p, hyperbolicDensity (chernSimonsDensity f) p = ((-2 * D p : ℝ) : ℂ) + 1 / 2 * E p :=
    fun p => by
    have hfg : f = fun q => g q * b q := funext fun q => (mul_inv_cancel_left _ _).symm
    have hb0 : chernSimonsDensity b (coords p) = 0 :=
      chernSimonsDensity_eq_zero_of_coset (hmem p)
        ((hb.contDiffAt (isOpen_upperHalf.mem_nhds (hmem p))).differentiableAt two_ne_zero) 1
        det_one ((isOpen_upperHalf.mem_nhds (hmem p) : _ ∈ 𝓝 (coords p)) |>
          Filter.mem_of_superset <| fun z hz => by
            simpa using (triangularPart_entries f hz).1)
    conv_lhs => rw [hfg]
    simp only [hyperbolicDensity, E, D]
    rw [chernSimonsDensity_mul (hmem p) (hg.contDiffAt (isOpen_upperHalf.mem_nhds (hmem p)))
      (hb.contDiffAt (isOpen_upperHalf.mem_nhds (hmem p))), hb0,
      (unitaryPart_forms hf (hmem p)).1, ← coordinateCurl_mixedForm hg hb (hmem p)]
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have hEc : Continuous E := by
    refine ((continuous_snd.comp continuous_coords).pow 3).smul ?_
    exact (((apply ℝ (ℂ × ℝ) ℂ tangentBasis).continuous.comp
      (alternatizeUncurryFinCLM ℝ _ _).continuous).comp_continuousOn
        (hd.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl)).comp_continuous
      continuous_coords fun p => p.t_pos
  have hDsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → D p = 0 := fun p hp => by
    simp [D, hyperbolicDensity, (hs.eq_zero_of_notMem hu hK hp (fun _ => 0) 0).1]
  have hEsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → E p = 0 := fun p hp => by
    have hev : ∀ᶠ y in 𝓝 (coords p), gaugeEntries f y 1 0 = 0 := by
      rw [← map_coords_nhds, eventually_map]
      obtain ⟨s, hs'⟩ := exists_finset_eventually_notMem hu hK p
      have hout : ∀ᶠ q in 𝓝 p, ∀ γ ∈ s, γ • q ∉ K := (Finset.eventually_all s).2 fun γ _ =>
        (γ.1.continuous.continuousAt (x := p)).eventually
          (hK.isClosed.isOpen_compl.mem_nhds (hp γ))
      classical
      filter_upwards [hs', hout] with q hq hq'
      rw [gaugeEntries_coords]
      exact htri q fun γ => if hγ : γ ∈ s then hq' γ hγ else hq γ hγ
    have h0 : hyperbolicDensity (chernSimonsDensity f) p = 0 := by
      rw [hyperbolicDensity, chernSimonsDensity_eq_zero_of_coset (hmem p)
        ((hf.contDiffAt (isOpen_upperHalf.mem_nhds (hmem p))).differentiableAt two_ne_zero) 1
        det_one (hev.mono fun z hz => by simpa using hz), smul_zero]
    rw [hpt, hDsupp p hp] at h0
    simpa using h0
  have hiE : IntegrableOn E F := integrableOn_of_invariant hF hEc
    ((hηinv.extDeriv hd).hyperbolicDensity_smul hor) hK hEsupp
  have hiD : IntegrableOn D F := integrableOn_of_invariant hF hs.continuous_hyperbolicDensity
    (hs.hyperbolicDensity_smul hor) hK hDsupp
  have hiD' : IntegrableOn (fun p => ((-2 * D p : ℝ) : ℂ)) F := (hiD.const_mul (-2)).ofReal
  have hzero : (∫ p in F, E p).re = 0 := by
    have h := setIntegral_extDeriv_eq_zero hu hor hF hrinv hrd hK hrsupp
    have he : ∀ p, hyperbolicDensity (fun y => extDeriv (realPartForm η) y tangentBasis) p =
        ((Complex.reCLM (E p) : ℝ) : ℂ) := fun p => by
      simp only [hyperbolicDensity, E]
      rw [extDeriv_realPartForm
        ((hd.contDiffAt (isOpen_upperHalf.mem_nhds (hmem p))).differentiableAt one_ne_zero)]
      simp [-Complex.ofReal_pow]
    rw [funext he, integral_complex_ofReal, Complex.ofReal_eq_zero,
      Complex.reCLM.integral_comp_comm hiE] at h
    exact h
  obtain ⟨k, hk⟩ := hs.exists_int_setIntegral hu hor hF hK
  refine ⟨-2 * k, ?_⟩
  rw [funext hpt, integral_add hiD' (hiE.const_mul (1 / 2 : ℂ)), integral_complex_ofReal,
    integral_const_mul, integral_const_mul, hk, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    hzero]
  norm_num
  ring

end VolumeConjecture.Expansion

end
