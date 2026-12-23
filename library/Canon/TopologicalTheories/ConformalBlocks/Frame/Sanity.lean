/-
Tests of the change of preferred frames.
-/
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.Bordism.IntegralLagrangian.Sanity
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.FrameAgreement
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.TorusStructure
import Canon.Lemmas.LinearAlgebra.WallTripleIndexLines
import Canon.Lemmas.QuantisationTheory.FrameExponent.Siegel
import Canon.Lemmas.QuantisationTheory.FrameExponent.DualBases
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearRatio
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PeriodsUnique
import Canon.Lemmas.FurtherNotions.Ghost.ChangeOfFrame
import Canon.Lemmas.FurtherNotions.Ghost.FrameLogarithmPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.FrameExponent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tests of the preferred frames

* Central charges at small rank and level.
* The logarithm followed from the cusp is that of `τ / i` on the upper half plane, of `i τ` on the
  lower one and real for a real number.  It does not depend on the integral bases, adds up over
  handles, and a singular matrix has none.  On Siegel's half space of every genus it is the
  continuous logarithm of `det (Z / i)` that vanishes at `i`.
* On every curve two Lagrangian subgroups have exactly one frame exponent, a logarithm of `det R` up
  to multiples of `π i / 2`, whose imaginary part is Souriau's.  Three subgroups compose with Wall's
  index, and the change of the frames is `det (C Z + D)`.  The exponents are the logarithms which
  compare the preferred sections of the ghost theory, continuous over families of curves.
* On a torus the exponent of the two circles is `log (τ / i)` for `τ = 2 π i / (P + 2 π i k)`, and
  no other number; the powers of the frames compose when the integers change by the triple index.
* Subgroups that are not Lagrangian and an atlas that is no complex structure have no exponent.
-/

noncomputable section

open Complex BordismB

namespace FarTopology.ConformalBlocks.FrameTests

theorem centralCharge_two_one : centralCharge 2 1 = 1 := by
  unfold centralCharge; norm_num

theorem centralCharge_three_two : centralCharge 3 2 = 16 / 5 := by
  unfold centralCharge; norm_num

theorem centralCharge_level_one {N : ℕ} (hN : 1 ≤ N) : centralCharge N 1 = (N : ℂ) - 1 := by
  have h : ((1 : ℂ) + N) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero N ∘ fun h => by omega
  unfold centralCharge
  push_cast
  field_simp
  ring

section Branch

/-- The logarithm of a one by one matrix, through the ratio `conj z / z`. -/
theorem isCuspLogarithm_fin_one {z : ℂ} (hz : z ≠ 0) (Λ : ℂ) :
    IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => z) Λ ↔
      Λ = (Real.log ‖z‖ : ℂ) + (-(1 / 2 : ℝ) * (if z⁻¹ * starRingEnd ℂ z = 1 then 0
        else Complex.arg (-(z⁻¹ * starRingEnd ℂ z))) : ℝ) * I := by
  have h : ((Matrix.of fun _ _ : Fin 1 => z)⁻¹ *
      (Matrix.of fun _ _ : Fin 1 => z).map (starRingEnd ℂ)).charpoly =
      Polynomial.X - Polynomial.C (z⁻¹ * starRingEnd ℂ z) := by
    rw [Matrix.inv_def, Matrix.charpoly, Matrix.det_fin_one]
    simp [Matrix.charmatrix, Ring.inverse_eq_inv']
  refine (Supplements.exists_continuousOn_iff_eq_frameExponent (by simpa using hz)
    fun w hw => ?_).trans ?_
  · rw [h, Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hw
    rw [hw, norm_mul, norm_inv, RCLike.norm_conj, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  · rw [frameExponent, frameArgument, h, Polynomial.roots_X_sub_C, Multiset.map_singleton,
      Multiset.sum_singleton, Matrix.det_fin_one]
    rfl

/-- **On the upper half plane it is the principal logarithm of `τ / i`**, the branch of Siegel's
half space in genus one. -/
theorem isCuspLogarithm_upper {z : ℂ} (hz : 0 < z.im) (Λ : ℂ) :
    IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => z) Λ ↔ Λ = Complex.log (z / I) := by
  have hre : 0 < (z / I).re := by simpa [Complex.div_I] using hz
  set u := z / I with hu
  have hu0 : u ≠ 0 := fun h => by simp [h] at hre
  obtain ⟨h1, h2⟩ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have hπ := Real.pi_pos
  have hne : Complex.arg u ≠ Real.pi := by linarith
  have hzu : z = I * u := by rw [hu]; field_simp
  have hlam : z⁻¹ * starRingEnd ℂ z = -(starRingEnd ℂ u * u⁻¹) := by
    rw [hzu, map_mul, mul_inv, Complex.conj_I]
    field_simp
  have harg : Complex.arg (starRingEnd ℂ u * u⁻¹) = -Complex.arg u + -Complex.arg u := by
    have e1 : Complex.arg (starRingEnd ℂ u) = -Complex.arg u := by rw [Complex.arg_conj, if_neg hne]
    have e2 : Complex.arg u⁻¹ = -Complex.arg u := by rw [Complex.arg_inv, if_neg hne]
    rw [Complex.arg_mul (by simpa using hu0) (inv_ne_zero hu0) (by rw [e1, e2]; exact
      ⟨by linarith, by linarith⟩), e1, e2]
  have hone : z⁻¹ * starRingEnd ℂ z ≠ 1 := fun h => by
    rw [hlam] at h
    have := congrArg Complex.arg (neg_eq_iff_eq_neg.1 h)
    rw [harg, Complex.arg_neg_one] at this
    linarith
  rw [isCuspLogarithm_fin_one (fun h => by simp [h] at hz), if_neg hone, hlam, neg_neg, harg,
    Complex.log, hzu, norm_mul, Complex.norm_I, one_mul,
    show -(1 / 2 : ℝ) * (-Complex.arg u + -Complex.arg u) = Complex.arg u by ring]

/-- At `τ = 1 + i` the imaginary part is `-π / 4`. -/
theorem isCuspLogarithm_one_add_I (Λ : ℂ) :
    IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => 1 + I) Λ ↔
      Λ = (Real.log 2 / 2 : ℝ) + (-(Real.pi / 4) : ℝ) * I := by
  have hπ := Real.pi_pos
  have e : (1 + I) / I = Complex.exp ((Real.log 2 / 2 : ℝ) + (-(Real.pi / 4) : ℝ) * I) := by
    have h : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [mul_div_assoc', Real.mul_self_sqrt zero_le_two, div_self two_ne_zero]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_half, Real.exp_log zero_lt_two,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.div_I]
    apply Complex.ext <;> simp [h]
  have him : ((Real.log 2 / 2 : ℝ) + (-(Real.pi / 4) : ℝ) * I : ℂ).im = -(Real.pi / 4) := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  rw [isCuspLogarithm_upper (by simp), e, Complex.log_exp] <;> rw [him] <;> linarith

/-- A class common to the two subgroups gives a real number, and the logarithm is real. -/
theorem isCuspLogarithm_real {x : ℝ} (hx : x ≠ 0) (Λ : ℂ) :
    IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => (x : ℂ)) Λ ↔ Λ = Real.log |x| := by
  rw [isCuspLogarithm_fin_one (by simpa using hx), if_pos (by simp [hx])]
  simp

/-- A matrix that is not invertible has no logarithm. -/
theorem not_isCuspLogarithm_of_det_eq_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (h : R.det = 0) (Λ : ℂ) : ¬ IsCuspLogarithm R Λ := by
  rintro ⟨f, -, hf, -⟩
  have h1 := hf 1 le_rfl
  rw [show (Matrix.of fun i j => (⟨(R i j).re, 1 * (R i j).im⟩ : ℂ)) = R from
    Matrix.ext fun i j => by simp, h, zero_pow four_ne_zero] at h1
  exact Complex.exp_ne_zero _ h1

/-- **An integral change of the bases of the two subgroups does not change the logarithm.** -/
theorem isCuspLogarithm_change_basis {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (Q P : Matrix (Fin n) (Fin n) ℤ) (hQ : IsUnit Q.det) (hP : IsUnit P.det) (Λ : ℂ) :
    IsCuspLogarithm ((Int.castRingHom ℂ).mapMatrix Q * R * (Int.castRingHom ℂ).mapMatrix P) Λ ↔
      IsCuspLogarithm R Λ := by
  have hdet : ∀ t : ℝ, (Matrix.of fun i j => (⟨(((Int.castRingHom ℂ).mapMatrix Q * R *
      (Int.castRingHom ℂ).mapMatrix P) i j).re, t * (((Int.castRingHom ℂ).mapMatrix Q * R *
        (Int.castRingHom ℂ).mapMatrix P) i j).im⟩ : ℂ)).det ^ 4 =
      (Matrix.of fun i j => (⟨(R i j).re, t * (R i j).im⟩ : ℂ)).det ^ 4 := fun t => by
    have e : (Matrix.of fun i j => (⟨(((Int.castRingHom ℂ).mapMatrix Q * R *
        (Int.castRingHom ℂ).mapMatrix P) i j).re, t * (((Int.castRingHom ℂ).mapMatrix Q * R *
          (Int.castRingHom ℂ).mapMatrix P) i j).im⟩ : ℂ)) =
        (Int.castRingHom ℂ).mapMatrix Q *
          (Matrix.of fun i j => (⟨(R i j).re, t * (R i j).im⟩ : ℂ)) *
            (Int.castRingHom ℂ).mapMatrix P := by
      ext i j
      apply Complex.ext
      · simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      · simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hunit : ∀ M : Matrix (Fin n) (Fin n) ℤ, IsUnit M.det →
        ((Int.castRingHom ℂ).mapMatrix M).det ^ 4 = 1 := fun M hM => by
      rw [← RingHom.map_det]
      rcases Int.isUnit_iff.1 hM with h | h <;> norm_num [h]
    rw [e, Matrix.det_mul, Matrix.det_mul, mul_pow, mul_pow, hunit Q hQ, hunit P hP, one_mul,
      mul_one]
  simp only [IsCuspLogarithm, hdet]

/-- On the lower half plane it is the principal logarithm of `i τ`. -/
theorem isCuspLogarithm_lower {z : ℂ} (hz : z.im < 0) (Λ : ℂ) :
    IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => z) Λ ↔ Λ = Complex.log (z * I) := by
  have e : (Int.castRingHom ℂ).mapMatrix (-1 : Matrix (Fin 1) (Fin 1) ℤ) *
      (Matrix.of fun _ _ : Fin 1 => z) * (Int.castRingHom ℂ).mapMatrix 1 =
        Matrix.of fun _ _ : Fin 1 => -z := by
    rw [map_neg, map_one, neg_one_mul, mul_one]
    rfl
  rw [← isCuspLogarithm_change_basis _ (-1) 1 (by simp) (by simp), e,
    isCuspLogarithm_upper (by simpa using hz), Complex.div_I, neg_mul, neg_neg]

/-- **Handles add up**: a sum of logarithms of numbers is one of their diagonal matrix. -/
theorem isCuspLogarithm_diagonal {n : ℕ} {d Λ : Fin n → ℂ}
    (h : ∀ i, IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => d i) (Λ i)) :
    IsCuspLogarithm (Matrix.diagonal d) (∑ i, Λ i) := by
  choose f hc he hl h1 using h
  refine ⟨fun t => ∑ i, f i t, continuousOn_finsetSum _ fun i _ => hc i, fun t ht => ?_, ?_,
    Finset.sum_congr rfl fun i _ => h1 i⟩
  · have e : (Matrix.of fun i j => (⟨(Matrix.diagonal d i j).re, t * (Matrix.diagonal d i j).im⟩ :
        ℂ)) = Matrix.diagonal fun i => (⟨(d i).re, t * (d i).im⟩ : ℂ) := by
      ext i j
      rcases eq_or_ne i j with rfl | h <;> apply Complex.ext <;> simp [*]
    rw [e, Matrix.det_diagonal, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (he i t ht).trans (by simp)
  · simpa using tendsto_finsetSum Finset.univ fun i _ => hl i

end Branch

/-- The intersection form of the torus in the basis `A`, `B`. -/
def torusForm : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun v w => v.1 * w.2 - v.2 * w.1)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a b c => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a b c => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- With `τ = i`: the frames of `A`, `B` and of `B`, `A + B` compose to that of `A`, `A + B` when
the integers lose one, the index of the three lines. -/
theorem frameFactor_comp_torus (c : ℂ) (s t : ℤ) {x y z : ℂ}
    (hx : IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => I) x)
    (hy : IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => 1 - I) y)
    (hz : IsCuspLogarithm (Matrix.of fun _ _ : Fin 1 => 1 + I) z) :
    frameFactor c x s * frameFactor c y t = frameFactor c z (s + t - 1) := by
  rw [isCuspLogarithm_upper (by simp), div_self I_ne_zero, Complex.log_one] at hx
  rw [isCuspLogarithm_lower (by simp), show (1 - I) * I = 1 + I by
    rw [sub_mul, one_mul, I_mul_I, sub_neg_eq_add, add_comm]] at hy
  have hr := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp : 0 < (1 + I).re)))
  have hne : 1 + I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  rw [isCuspLogarithm_upper (by simp), Complex.div_I, neg_eq_neg_one_mul, mul_comm _ I, ← mul_assoc,
    neg_one_mul, (Complex.log_mul_eq_add_log_iff (neg_ne_zero.2 I_ne_zero) hne).2 (by
      rw [Complex.arg_neg_I]
      constructor <;> linarith [Real.pi_pos]), Complex.log_neg_I, ← hy] at hz
  rw [hx, hz, frameFactor, frameFactor, frameFactor, ← Complex.exp_add]
  push_cast
  ring_nf

open LinearMap.BilinForm in
/-- The three lines of `frameFactor_comp_torus` have the triple index one. -/
theorem wallTripleIndex_torus
    (hA : ∀ v ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)), ∀ w ∈ ℝ ∙ ((1 : ℝ), (0 : ℝ)), torusForm v w = 0)
    (hB : ∀ v ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)), ∀ w ∈ ℝ ∙ ((0 : ℝ), (1 : ℝ)), torusForm v w = 0)
    (hC : ∀ v ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)), ∀ w ∈ ℝ ∙ ((-1 : ℝ), (-1 : ℝ)), torusForm v w = 0) :
    wallTripleIndex torusForm hA hB hC = 1 := by
  rw [wallTripleIndex_lines (by simp)]
  simp [torusForm]

theorem frameFactor_zero_zero (c : ℂ) : frameFactor c 0 0 = 1 := by
  simp [frameFactor]

/-- One unit of the integer gives the anomaly `exp (-π i c / 4)`. -/
theorem frameFactor_anomaly : frameFactor 2 0 1 = -I := by
  have h : (2 : ℂ) / 2 * 0 - (Real.pi : ℂ) * I * 2 * ((1 : ℤ) : ℂ) / 4 =
      -((Real.pi : ℂ) / 2 * I) := by push_cast; ring
  rw [frameFactor, h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- The exponential of the exponent is the multiplier `c / 2` of the determinant. -/
theorem frameFactor_half (Λ : ℂ) : frameFactor 2 Λ 0 = Complex.exp Λ := by
  simp [frameFactor]

section Siegel

open QuantisationTheory

/-- **In every genus the logarithm followed from the cusp is, on Siegel's half space, the continuous
logarithm of `det (Z / i)` that vanishes at `Z = i`**; and there is such a one. -/
theorem isCuspLogarithm_siegel {n : ℕ} :
    (∃ F : Matrix (Fin n) (Fin n) ℂ → ℂ, ContinuousOn F (siegelHalfSpace n) ∧
      (∀ Z ∈ siegelHalfSpace n, Complex.exp (F Z) = (-Complex.I • Z).det) ∧
        F (Complex.I • 1) = 0) ∧
    ∀ F : Matrix (Fin n) (Fin n) ℂ → ℂ, ContinuousOn F (siegelHalfSpace n) →
      (∀ Z ∈ siegelHalfSpace n, Complex.exp (F Z) = (-Complex.I • Z).det) →
        F (Complex.I • 1) = 0 → ∀ Z ∈ siegelHalfSpace n, ∀ Λ, IsCuspLogarithm Z Λ ↔ Λ = F Z :=
  ⟨⟨frameExponent, continuousOn_frameExponent_siegel, fun _ => exp_frameExponent_of_mem_siegel,
    frameExponent_I_smul_one⟩, fun F hF hexp h0 Z hZ Λ => by
    rw [frameExponent_eq_of_continuousOn hF hexp h0 hZ]
    exact Supplements.exists_continuousOn_iff_eq_frameExponent (det_ne_zero_of_mem_siegel hZ)
      fun z hz => (norm_eq_one_and_ne_one_of_mem_roots hZ hz).1⟩

/-- **The factor of charge `2 k` is the `k`-th power of the determinant of the frames.** -/
theorem frameFactor_siegel_pow {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ siegelHalfSpace n) {Λ : ℂ} (hΛ : IsCuspLogarithm Z Λ) (k : ℕ) :
    frameFactor (2 * k) Λ 0 = (-Complex.I • Z).det ^ k := by
  obtain ⟨⟨F, hF, hexp, h0⟩, h⟩ := isCuspLogarithm_siegel (n := n)
  rw [← hexp Z hZ, ← (h F hF hexp h0 Z hZ Λ).1 hΛ, ← Complex.exp_nat_mul, frameFactor]
  congr 1
  push_cast
  ring

/-- **On every curve the exponent of two transverse subgroups with dual bases is the continuous
logarithm of `det (Z / i)`** that vanishes at `Z = i`, with `Z` their matrix of periods in those
bases. -/
theorem isFrameExponent_dual_bases {S : MarkedSurface} (C : ComplexStructure S.surface) {n : ℕ}
    {A B : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B)
    {a b : Fin n → AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1}
    {γ δ : Fin n → ℝ → S.surface.carrier} {ω : Fin n → CovectorField S.surface.carrier}
    (hAB : ∀ i j, S.cupForm (a i) (b j) = if i = j then 1 else 0)
    (hsa : Submodule.span ℤ (Set.range a) = A) (hsb : Submodule.span ℤ (Set.range b) = B)
    (hγ : ∀ i, IsDualLoop S.surface (a i) (γ i) ∧ IsDualLoop S.surface (b i) (δ i))
    (hω : ∀ j, ω j ∈ @holomorphicForms S.surface.carrier _ _ C.chartedSpace)
    (hnorm : ∀ i j, pathIntegral (ω j) (γ i) = if i = j then 1 else 0)
    {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : ContinuousOn F (siegelHalfSpace n))
    (hexp : ∀ Z ∈ siegelHalfSpace n, Complex.exp (F Z) = (-Complex.I • Z).det)
    (h0 : F (Complex.I • 1) = 0) (Λ : ℂ) :
    @IsFrameExponent S.surface C.chartedSpace A B Λ ↔
      Λ = F (Matrix.of fun i j => pathIntegral (ω j) (δ i)) := by
  let := C.chartedSpace
  have hZ := periodRatio_mem_siegel C hA hB hAB hsa hsb hγ hω hnorm
  have hlin : ∀ (u v : Fin n → AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)
      (p : AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1 →
        AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] ℤ),
      (∀ i j, p (v j) (u i) = if i = j then 1 else 0) → LinearIndependent ℤ u := by
    intro u v p h
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have := congrArg (p (v i)) hg
    simpa [h] using this
  have h : IsFrameExponent S.surface A B (frameExponent (Matrix.of fun i j =>
      pathIntegral (ω j) (δ i))) :=
    IsPeriodRatio.isFrameExponent C hA hB ⟨a, b, γ, δ, ω, hlin a b S.cupForm.flip hAB, hsa,
      hlin b a S.cupForm (fun i j => by rw [hAB j i]; simp [eq_comm]), hsb, hγ, hω,
      fun i j => ⟨hnorm i j, rfl⟩⟩
  rw [frameExponent_eq_of_continuousOn hF hexp h0 hZ]
  exact ⟨fun hΛ => hΛ.unique h, fun e => e ▸ h⟩

/-- **The factor between the two frames is the automorphy factor `det (C Z + D)`**: with `Z` the
periods over classes `b` of the forms normalised on `a`, the periods over the classes
`C b + D a` are `C Z + D`. -/
theorem periods_eq_automorphy {S : MarkedSurface} (J : ComplexStructure S.surface) {n : ℕ}
    {a b d : Fin n → AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1}
    {γ δ ε : Fin n → ℝ → S.surface.carrier} {ω : Fin n → CovectorField S.surface.carrier}
    (C D : Matrix (Fin n) (Fin n) ℤ) (hd : ∀ i, d i = ∑ j, (C i j • b j + D i j • a j))
    (hγ : ∀ i, IsDualLoop S.surface (a i) (γ i)) (hδ : ∀ i, IsDualLoop S.surface (b i) (δ i))
    (hε : ∀ i, IsDualLoop S.surface (d i) (ε i))
    (hω : ∀ j, ω j ∈ @holomorphicForms S.surface.carrier _ _ J.chartedSpace)
    (hnorm : ∀ i j, pathIntegral (ω j) (γ i) = if i = j then 1 else 0) :
    (Matrix.of fun i j => pathIntegral (ω j) (ε i)) =
      C.map (Int.castRingHom ℂ) * (Matrix.of fun i j => pathIntegral (ω j) (δ i)) +
        D.map (Int.castRingHom ℂ) := by
  let := J.chartedSpace
  obtain ⟨m, per, hper⟩ := exists_isPeriodMap J
  choose w hw using fun j => hper.exists_dotProduct (ω j) (hω j)
  ext i k
  have ha : ∀ j, w k ⬝ᵥ per (a j) = if j = k then 1 else 0 := fun j => by
    rw [← hw k _ _ (hγ j), hnorm]
  have hb : ∀ j, w k ⬝ᵥ per (b j) = pathIntegral (ω k) (δ j) := fun j => (hw k _ _ (hδ j)).symm
  rw [Matrix.of_apply, hw k _ _ (hε i), hd i, map_sum, dotProduct_sum]
  simp_rw [map_add, map_zsmul, dotProduct_add, dotProduct_smul, ha, hb]
  simp [Matrix.mul_apply, Finset.sum_add_distrib]

end Siegel

section Surface

variable (S : BordismB.ClosedOrientedManifold 2)

/-- Where the trivial subgroup is Lagrangian, as on a sphere, it has the frame exponent zero, and
no other. -/
theorem isFrameExponent_bot_iff (C : ComplexStructure S) (h : S.IsCupLagrangian ⊥) (Λ : ℂ) :
    @IsFrameExponent S C.chartedSpace ⊥ ⊥ Λ ↔ Λ = 0 := by
  let := C.chartedSpace
  have h0 := IsPeriodRatio.isFrameExponent C h h (R := (1 : Matrix (Fin 0) (Fin 0) ℂ))
    ⟨![], ![], ![], ![], ![], linearIndependent_empty_type, by simp, linearIndependent_empty_type,
      by simp, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rw [show frameExponent (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 by
    simp [frameExponent, frameArgument, Matrix.charpoly]] at h0
  exact ⟨fun h' => h'.unique h0, fun e => e ▸ h0⟩

end Surface

/-- **Subgroups that are not Lagrangian have no exponent**: on a torus the trivial one has none. -/
theorem not_isFrameExponent_bot_torus (k : ℤ) (Λ : ℂ) :
    ¬ @IsFrameExponent BordismB.flatTorus (PlumbedTorus.surfaceChartedSpace k) ⊥ ⊥ Λ :=
  fun h => BordismB.IntegralLagrangianSanity.not_isIntegralLagrangian_flatTorus.1 h.2.1

section Atlas

open Metric FarTopology.RoundSphere
open scoped Manifold ContDiff

attribute [local instance] RoundSphere.fact_finrank

/-- The sphere with every chart counted as holomorphic. -/
@[instance_reducible] def looseCharts :
    ChartedSpace ℂ (ClosedOrientedManifold.sphere 2).carrier where
  atlas := Set.univ
  chartAt := RoundSphere.chartedSpace.chartAt
  mem_chart_source := RoundSphere.chartedSpace.mem_chart_source
  chart_mem_atlas _ := trivial

/-- The shear `z ↦ z + |re z| i` of the plane, a homeomorphism that is not smooth. -/
def cornerShear : ℂ ≃ₜ ℂ where
  toFun z := z + ((|z.re| : ℝ) : ℂ) * I
  invFun z := z - ((|z.re| : ℝ) : ℂ) * I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **An atlas that is no complex structure has no exponent**: the atlas of all charts holds
charts which are not smooth. -/
theorem not_isFrameExponent_looseCharts (Λ : ℂ) :
    ¬ @IsFrameExponent (ClosedOrientedManifold.sphere 2) looseCharts ⊥ ⊥ Λ := by
  rintro ⟨⟨C, hC⟩, -⟩
  have h := C.contMDiffOn_chart
    ((poleChart pos).trans cornerShear.toOpenPartialHomeomorph) (by rw [hC]; trivial)
  have hm : poleInverse pos 0 ∈
      ((poleChart pos).trans cornerShear.toOpenPartialHomeomorph).source :=
    ⟨(poleChart pos).map_target (Set.mem_univ 0), Set.mem_univ _⟩
  have hd : ContDiffAt ℝ ∞ (fun z => cornerShear (poleCoordinate pos (poleInverse pos z))) 0 :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
      hm)).comp 0 (contMDiff_poleInverse pos).contMDiffAt)
  simp only [poleCoordinate_poleInverse] at hd
  refine not_differentiableAt_abs_zero ?_
  have h1 : DifferentiableAt ℝ (fun t : ℝ => (cornerShear (t : ℂ)).im) 0 :=
    Complex.imCLM.differentiableAt.comp 0 ((by simpa using hd.differentiableAt (by simp) :
      DifferentiableAt ℝ cornerShear ((0 : ℝ) : ℂ)).comp 0 Complex.ofRealCLM.differentiableAt)
  simpa [cornerShear] using h1

/-- A stereographic chart followed by complex conjugation. -/
def mirrorChart (σ : Sign) :
    OpenPartialHomeomorph (ClosedOrientedManifold.sphere 2).carrier ℂ :=
  (poleChart σ).transHomeomorph conjLIE.toHomeomorph

/-- The sphere with its stereographic charts followed by complex conjugation. -/
@[instance_reducible] def mirrorCharts :
    ChartedSpace ℂ (ClosedOrientedManifold.sphere 2).carrier where
  atlas := Set.range mirrorChart
  chartAt p := if 0 ≤ p.1 0 then mirrorChart pos else mirrorChart neg
  mem_chart_source p := by
    split_ifs with h
    · exact (mem_poleChart_source (σ := pos)).2 (by simp only [pos]; linarith)
    · exact (mem_poleChart_source (σ := neg)).2 (by simp only [neg]; linarith)
  chart_mem_atlas p := by split_ifs <;> exact Set.mem_range_self _

/-- Complex conjugation does not preserve the orientation of the plane. -/
theorem not_preservesAt_conj (z : ℂ) :
    ¬ planeOrientation.PreservesAt planeOrientation conjLIE z := by
  rintro ⟨A, hA, h⟩
  have hA' : A = conjLIE.toLinearEquiv := LinearEquiv.ext fun v => by
    rw [hA, mfderiv_eq_fderiv]
    exact DFunLike.congr_fun conjLIE.toContinuousLinearEquiv.fderiv v
  subst hA'
  let x : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) := planeOrientation.toFun z
  have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ ℂ)) conjLIE.toLinearEquiv x = x :=
    (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ ℂ) _).symm.trans h
  rw [_root_.Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _), det_conjLIE] at h1
  norm_num at h1

/-- **The charts must preserve the orientation**: the sphere with conjugated charts, a Riemann
surface of the other orientation, has no exponent. -/
theorem not_isFrameExponent_mirrorCharts (Λ : ℂ) :
    ¬ @IsFrameExponent (ClosedOrientedManifold.sphere 2) mirrorCharts ⊥ ⊥ Λ := by
  rintro ⟨⟨C, hC⟩, -⟩
  have hm : poleInverse pos 0 ∈ (poleChart pos).source :=
    (poleChart pos).map_target (Set.mem_univ 0)
  have h := C.preservesAt_chart (mirrorChart pos) (by rw [hC]; exact Set.mem_range_self _)
    (poleInverse pos 0) hm
  exact not_preservesAt_conj _ ((preservesAt_poleChart pos hm).of_comp_right h
    conjLIE.toContinuousLinearEquiv.differentiable.mdifferentiable.mdifferentiableAt
    (((contMDiffOn_poleChart pos).contMDiffAt
      ((poleChart pos).open_source.mem_nhds hm)).mdifferentiableAt (by simp)))

end Atlas

/-- **Frame exponents of two Lagrangian subgroups agree, and those of three compose with
Wall's index**: `Λ(A, B) + Λ(B, D) - Λ(A, D) = (π i / 2) σ(A, B, D)`. -/
theorem isFrameExponent_unique_and_cocycle {S : MarkedSurface} (C : ComplexStructure S.surface)
    {A B D : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0)
    (hD : ∀ a ∈ D, ∀ b ∈ D, S.cupForm a b = 0) (hA' : S.surface.IsCupLagrangian A)
    (hB' : S.surface.IsCupLagrangian B) (hD' : S.surface.IsCupLagrangian D) {x x' y z : ℂ}
    (hx : @IsFrameExponent S.surface C.chartedSpace A B x)
    (hx' : @IsFrameExponent S.surface C.chartedSpace A B x')
    (hy : @IsFrameExponent S.surface C.chartedSpace B D y)
    (hz : @IsFrameExponent S.surface C.chartedSpace A D z) :
    x' = x ∧ x + y - z = (Real.pi : ℂ) * I / 2 * (S.wallIndex A B D hA hB hD : ℂ) :=
  ⟨hx'.unique hx, IsFrameExponent.add_sub C hA hB hD hA' hB' hD' hx hy hz⟩

/-- **On every curve two Lagrangian subgroups have exactly one frame exponent**, and a matrix of
periods comparing them is invertible, of as many rows as there are independent holomorphic forms:
the forms normalised on the first subgroup are a basis. -/
theorem existsUnique_isFrameExponent {S : MarkedSurface} (C : ComplexStructure S.surface)
    {A B : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B) :
    (∃! x, @IsFrameExponent S.surface C.chartedSpace A B x) ∧
      ∀ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℂ), @IsPeriodRatio S.surface C.chartedSpace A B n R →
        R.det ≠ 0 ∧ n = Module.finrank ℂ
          (@RiemannSurface.holomorphicOneForms S.surface.carrier _ C.chartedSpace) := by
  let := C.chartedSpace
  refine ⟨?_, fun n R hR => ?_⟩
  · obtain ⟨n, R, hR⟩ := exists_isPeriodRatio C hA hB
    have h := hR.isFrameExponent C hA hB
    exact ⟨_, h, fun y hy => hy.unique h⟩
  · have hn : n = Module.finrank ℂ (RiemannSurface.holomorphicOneForms S.surface.carrier) := by
      obtain ⟨a, b, γ, δ, ω, ha, hsa, -⟩ := hR
      exact (finrank_eq_and_exists_periods_eq C hA ha hsa).1
    obtain ⟨m, per, hper⟩ := exists_isPeriodMap C
    obtain ⟨rfl, a, b, W, -, -, -, hsb, hPW, rfl⟩ := hper.eq_ratio hA hR
    have hdet := congrArg Matrix.det hPW
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    rw [Matrix.det_mul]
    exact ⟨mul_ne_zero (hper.det_periodMatrix_ne_zero hB hsb) (right_ne_zero_of_mul_eq_one hdet),
      hn⟩

/-- **The exponent is a logarithm of `det R` up to multiples of `π i / 2`**: its fourth power is
that of the determinant, for every comparison of two Lagrangian subgroups on every curve. -/
theorem exp_four_mul_eq_det_pow_four {S : MarkedSurface} (C : ComplexStructure S.surface)
    {A B : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)} {Λ : ℂ}
    (hΛ : @IsFrameExponent S.surface C.chartedSpace A B Λ) {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : @IsPeriodRatio S.surface C.chartedSpace A B n R) : Complex.exp (4 * Λ) = R.det ^ 4 :=
  FurtherNotions.Ghost.exp_four_mul_of_isFrameExponent C hΛ hR

/-- **The exponent compares the preferred frames of the ghost vacua** of the two subgroups at the
points of a curve: the first is `exp Λ` times the second, up to a fourth root of unity. -/
theorem preferredFrame_pow_four {S : MarkedSurface} {m : ℕ} {c : PointedCurve S m}
    {A B : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)} {Λ : ℂ}
    (hΛ : @IsFrameExponent S.surface c.complexStructure.chartedSpace A B Λ)
    {e e' : Module.Dual ℂ (FurtherNotions.Ghost.Fock (PointIndex S m))}
    (he : FurtherNotions.Ghost.IsPreferredFrame c A e)
    (he' : FurtherNotions.Ghost.IsPreferredFrame c B e')
    (v : FurtherNotions.Ghost.Fock (PointIndex S m)) :
    e v ^ 4 = (Complex.exp Λ * e' v) ^ 4 := by
  rw [he.pow_four hΛ he', mul_pow, ← Complex.exp_nat_mul]
  rfl

open FurtherNotions.Ghost in
/-- **The exponents are the logarithms which compare the preferred sections of the ghost theory.**
On a pointed curve a function `Λ` of two Lagrangian subgroups gives their exponents exactly when it
compares the preferred frames of the ghost vacua: where two subgroups meet in corank `k`, the frame
of the first is `i ^ k exp Λ` times that of the second, up to a sign, with `|Im Λ| ≤ k π / 2`, and
the values for three subgroups compose with Wall's index. -/
theorem forall_isFrameExponent_iff_preferredFrame {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    (Λ : LagrangianSubgroup S → LagrangianSubgroup S → ℂ) :
    (∀ A B : LagrangianSubgroup S,
      @IsFrameExponent S.surface c.complexStructure.chartedSpace A.1 B.1 (Λ A B)) ↔
    (∀ (A B : LagrangianSubgroup S) (k : ℕ),
      Module.finrank ℤ ↥(A.1 ⊓ B.1) + k = Module.finrank ℤ A.1 →
        |(Λ A B).im| ≤ k * (Real.pi / 2) ∧
          ∀ e e', IsPreferredFrame c A.1 e → IsPreferredFrame c B.1 e' →
            e = (I ^ k * exp (Λ A B)) • e' ∨ e = -(I ^ k * exp (Λ A B)) • e') ∧
      ∀ A B D : LagrangianSubgroup S, Λ A B + Λ B D = Λ A D + Real.pi * I / 2 *
        S.wallIndex A.1 B.1 D.1 (A.2.apply_eq_zero S.isCupPairing_cupForm)
          (B.2.apply_eq_zero S.isCupPairing_cupForm)
            (D.2.apply_eq_zero S.isCupPairing_cupForm) := by
  refine ⟨isFrameLogarithm_of_isFrameExponent c, fun h A B => ?_⟩
  rw [IsFrameLogarithm.eq_frameLogarithm (c := c) h]
  exact isFrameExponent_frameLogarithm c A B

/-- **The branch is that of Teichmüller space**: along a smooth path of pointed curves the exponent
of two subgroups is continuous, so its multiples give powers of the preferred sections over the
path. -/
theorem continuous_isFrameExponent {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (A B : LagrangianSubgroup S) {Λ : ℝ → ℂ}
    (hΛ : ∀ t, @IsFrameExponent S.surface (c t).complexStructure.chartedSpace A.1 B.1 (Λ t)) :
    Continuous Λ := by
  have h (t : ℝ) : Λ t = frameLogarithm (c t) A B :=
    let := (c t).complexStructure.chartedSpace
    (hΛ t).unique (isFrameExponent_frameLogarithm (c t) A B)
  exact (continuous_frameLogarithm hc A B).congr fun t => (h t).symm

/-- **The imaginary part is Souriau's**: minus half the sum of the arguments of `-λ` over the
eigenvalues `λ ≠ 1` of `R⁻¹ R̄`, for every matrix `R` of periods. -/
theorem isFrameExponent_iff_souriau {S : MarkedSurface} (C : ComplexStructure S.surface)
    {A B : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B) {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℂ} (hR : @IsPeriodRatio S.surface C.chartedSpace A B n R) (Λ : ℂ) :
    @IsFrameExponent S.surface C.chartedSpace A B Λ ↔ Λ.re = Real.log ‖R.det‖ ∧
      Λ.im = -(1 / 2 : ℝ) * ((R⁻¹ * R.map (starRingEnd ℂ)).charpoly.roots.map
        fun z => if z = 1 then 0 else Complex.arg (-z)).sum :=
  ConformalBlocks.isFrameExponent_iff_souriau C hA hB hR Λ

section Torus

open Manifold.FlatTorus FarTopology.PlumbedTorus

/-- The ratio `2 π i / (P + 2 π i k)` of the periods of the torus of the potential. -/
def torusRatio (k : ℤ) : ℂ :=
  2 * Real.pi * I / ((period : ℂ) + 2 * Real.pi * I * k)

theorem period_pos : 0 < period := by
  have := strictMono_potential zero_lt_one
  rw [show (1 : ℝ) = 0 + 1 by norm_num, potential_add_one] at this
  linarith

theorem periodOne_add_ne_zero (k : ℤ) : (period : ℂ) + 2 * Real.pi * I * k ≠ 0 := fun h => by
  have h' := congrArg Complex.re h
  simp at h'
  linarith [period_pos]

/-- The forms normalised on the first circle have the periods `torusRatio k` on the second. -/
theorem isPeriodRatio_torus (k : ℤ) :
    letI := surfaceChartedSpace k
    IsPeriodRatio BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
      (Submodule.span ℤ {windingClassOne ℤ}) (Matrix.of fun _ _ : Fin 1 => torusRatio k) := by
  let := surfaceChartedSpace k
  have hP := periodOne_add_ne_zero k
  have hl : ∀ (p : EuclideanSpace ℝ (Fin 2)), pathIntegral (differential k)
      (Manifold.FlatTorus.proj ∘ PlumbedTorus.segment p) = cylinder k p - cylinder k 0 :=
      fun p => by
    rw [pathIntegral_differential (l := PlumbedTorus.segment p)
      (contDiff_id.smul contDiff_const)]
    simp [PlumbedTorus.segment]
  set c : ℂ := ((period : ℂ) + 2 * Real.pi * I * k)⁻¹
  have hint : ∀ γ : ℝ → BordismB.flatTorus.carrier,
      pathIntegral (c • differential k) γ = c * pathIntegral (differential k) γ :=
    fun γ => intervalIntegral.integral_const_mul _ _
  refine ⟨fun _ => windingClassTwo ℤ, fun _ => -windingClassOne ℤ,
    fun _ => Manifold.FlatTorus.proj ∘ PlumbedTorus.segment (pt 1 0),
    fun _ => Manifold.FlatTorus.proj ∘ PlumbedTorus.segment (pt 0 1),
    fun _ => c • differential k, ?_, ?_, ?_, ?_,
    fun _ => ⟨isDualLoop_segmentOne, isDualLoop_segmentTwo⟩,
    fun _ => Submodule.smul_mem _ _ (differential_mem_holomorphicForms k),
    fun i j => ⟨?_, ?_⟩⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [Fin.sum_univ_one] at hg
    have h : g 0 * periodForm ℤ (windingClassTwo ℤ) (windingClassOne ℤ) = 0 := by
      have h0 := congrArg (fun x => periodForm ℤ x (windingClassOne ℤ)) hg
      exact (LinearMap.map_smul₂ (periodForm ℤ) (g 0) _ _).symm.trans
        (h0.trans (LinearMap.map_zero₂ _ _))
    simpa [periodForm_windingClassTwo_windingClassOne, Subsingleton.elim i 0] using h
  · exact congrArg _ Set.range_const
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [Fin.sum_univ_one] at hg
    have h : g 0 * periodForm ℤ (-windingClassOne ℤ) (windingClassTwo ℤ) = 0 := by
      have h0 := congrArg (fun x => periodForm ℤ x (windingClassTwo ℤ)) hg
      exact (LinearMap.map_smul₂ (periodForm ℤ) (g 0) _ _).symm.trans
        (h0.trans (LinearMap.map_zero₂ _ _))
    simpa [periodForm_windingClassOne_windingClassTwo, Subsingleton.elim i 0] using h
  · refine (congrArg _ Set.range_const).trans (le_antisymm ?_ ?_) <;>
      refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
    · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    · have h : ∀ w : AlgebraicTopology.singularCohomologyB ℤ BordismB.flatTorus.carrier ℤ 1,
          w ∈ Submodule.span ℤ {-w} := fun w => by
        simpa using Submodule.neg_mem _ (Submodule.mem_span_singleton_self (R := ℤ) (-w))
      exact h (windingClassOne ℤ)
  · rw [Subsingleton.elim i j, if_pos rfl]
    refine (hint _).trans ((congrArg _ (hl _)).trans ?_)
    have ht := twist_add_one 0
    have hp := potential_add_one 0
    rw [zero_add] at ht hp
    simp [cylinder_apply, pt, ht, hp, c]
    field_simp
    ring
  · refine Eq.trans ?_ ((hint _).trans (congrArg _ (hl _))).symm
    simp [cylinder_apply, pt, c, torusRatio]
    ring

/-- The ratio of the periods lies in the upper half plane. -/
theorem im_torusRatio_pos (k : ℤ) : 0 < (torusRatio k).im := by
  have hP := period_pos
  have h0 := Complex.normSq_pos.2 (periodOne_add_ne_zero k)
  rw [torusRatio, Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num
  positivity

/-- On the torus the frames of the circles `A`, `B` compare by the logarithm of `τ / i` for
`τ = 2 π i / (P + 2 π i k)`, whatever bases, loops and forms are taken, and by nothing else. -/
theorem isFrameExponent_torus (k : ℤ) (Λ : ℂ) :
    @IsFrameExponent BordismB.flatTorus (surfaceChartedSpace k)
        (Submodule.span ℤ {windingClassTwo ℤ}) (Submodule.span ℤ {windingClassOne ℤ}) Λ ↔
      Λ = Complex.log (torusRatio k / I) := by
  let := surfaceChartedSpace k
  have hA := isIntegralLagrangian_flatTorus_span_windingClassTwo
  have hB := isIntegralLagrangian_flatTorus_span_windingClassOne
  have h := (isPeriodRatio_torus k).isFrameExponent (torusStructure k) hA hB
  rw [← isCuspLogarithm_upper (im_torusRatio_pos k),
    (isPeriodRatio_torus k).isCuspLogarithm_iff (torusStructure k) hA hB]
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- On the torus with `k = 0` the ratio is imaginary, with positive imaginary part as `A · B = 1`
asks, and the exponent is `log |τ|`. -/
theorem exists_periodRatio_torus :
    ∃ (_ : ChartedSpace ℂ BordismB.flatTorus.carrier) (τ : ℂ), 0 < τ.im ∧
      IsPeriodRatio BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
          (Submodule.span ℤ {windingClassOne ℤ}) (Matrix.of fun _ _ : Fin 1 => τ) ∧
      IsFrameExponent BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
          (Submodule.span ℤ {windingClassOne ℤ}) (Real.log ‖τ‖ : ℂ) := by
  have hP := period_pos
  have e : torusRatio 0 / I = ((2 * Real.pi / period : ℝ) : ℂ) := by
    rw [div_eq_iff I_ne_zero]
    simp [torusRatio]
    ring
  have e' : ‖torusRatio 0‖ = 2 * Real.pi / period := by
    rw [← div_one ‖torusRatio 0‖, ← Complex.norm_I, ← norm_div, e, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨surfaceChartedSpace 0, torusRatio 0, im_torusRatio_pos 0, isPeriodRatio_torus 0,
    (isFrameExponent_torus 0 _).2 ?_⟩
  rw [e, e', Complex.ofReal_log (by positivity)]

/-- **Each subgroup must be Lagrangian**: twice the line of a circle, which is not saturated, has
no exponent with that of the other circle, on either side. -/
theorem not_isFrameExponent_doubled (k : ℤ) (Λ : ℂ) :
    ¬ @IsFrameExponent BordismB.flatTorus (surfaceChartedSpace k)
        (Submodule.span ℤ {windingClassTwo ℤ + windingClassTwo ℤ})
        (Submodule.span ℤ {windingClassOne ℤ}) Λ ∧
      ¬ @IsFrameExponent BordismB.flatTorus (surfaceChartedSpace k)
        (Submodule.span ℤ {windingClassOne ℤ})
        (Submodule.span ℤ {windingClassTwo ℤ + windingClassTwo ℤ}) Λ :=
  ⟨fun h => BordismB.IntegralLagrangianSanity.not_isIntegralLagrangian_flatTorus.2.2 h.2.1,
    fun h => BordismB.IntegralLagrangianSanity.not_isIntegralLagrangian_flatTorus.2.2 h.2.2.1⟩

end Torus

end FarTopology.ConformalBlocks.FrameTests

end
