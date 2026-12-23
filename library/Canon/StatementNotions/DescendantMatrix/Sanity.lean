import Canon.StatementNotions.DescendantMatrix
import Canon.KnotResurgence.NeumannZagier.Sanity
import Canon.KnotResurgence.QDifference.Sanity
import Canon.Lemmas.Checks.StateIntegral.FaddeevProduct
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightAtOne
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightMatrix
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightRows
import Canon.Lemmas.StatementNotions.StateIntegral.LaurentCoefficients
import Canon.Lemmas.StatementNotions.StateIntegral.Longitude
import Canon.Lemmas.StatementNotions.StateIntegral.SisterAtOne
import Canon.Lemmas.StatementNotions.StateIntegral.TurnedQuad
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Tests: the state integral of a Neumann–Zagier datum and its factorisation
-/

noncomputable section

open Complex MeasureTheory

open scoped Real

namespace NeumannZagierDatum.DescendantTests

open NeumannZagierDatum.Sanity (figureEightDG)

/-- The integrand of Dimofte and Garoufalidis's gluing matrices of the figure-eight knot. -/
theorem stateIntegrand_figureEight {D : NeumannZagierDatum (Fin 2)} (hA : D.A = !![2, 2; 1, 1])
    (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1]) (b : ℂ) (u u' : Fin 2 → ℤ) (z : Fin 2 → ℂ) :
    D.stateIntegrand b u u' z =
      faddeevPhiC b (I * (b + b⁻¹) / 2 - z 0) * faddeevPhiC b (I * (b + b⁻¹) / 2 - z 1) *
        exp (-π * I * ((I * (b + b⁻¹) / 2 - z 0 - z 1) ^ 2 -
          (I * (b + b⁻¹) / 2) ^ 2 * (1 - D.f 0 - D.f 1))) *
            exp (2 * π * ((b * u 0 + b⁻¹ * u' 0) * z 0 + (b * u 1 + b⁻¹ * u' 1) * z 1)) := by
  have hQ : D.quadraticMatrix = !![1, 1; 1, 1] := by
    rw [quadraticMatrix, StatementNotions.StateIntegral.inv_B hB, hA]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hw : (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec (fun i => (D.ν i : ℂ)) = ![1, 1] := by
    rw [StatementNotions.StateIntegral.inv_B hB, hν]
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [stateIntegrand, hw, hQ]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
  congr 2
  congr 1
  simp
  ring

/-- **The source's formula.** For `b` in the open first quadrant put `ħ = 2πi b²` and `Z = 2πb z`,
and write `Lq = exp (-4π² / ħ)` and `LZ = 2πi Z / ħ`.  Where `0 < Im z < Re (b + b⁻¹)` the integrand
is the exponential of DG's formula (SIM) times the product of the quantum dilogarithms of DG's
formula (qdl), here multiplied by its denominator, times the monomials in `exp Z` and in `exp LZ`.
-/
theorem stateIntegrand_mul_tprod {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    {b : ℂ} (hb : 0 < b.re) (hb' : 0 < b.im) (u u' : ι → ℤ) {z : ι → ℂ}
    (hz : ∀ i, 0 < (z i).im ∧ (z i).im < (b + b⁻¹).re) {ħ Lq : ℂ} (hħ : ħ = 2 * π * I * b ^ 2)
    (hLq : Lq = exp (-4 * π ^ 2 / ħ)) {Z LZ : ι → ℂ} (hZ : ∀ i, Z i = 2 * π * b * z i)
    (hLZ : ∀ i, LZ i = 2 * π * I / ħ * Z i) {w : ι → ℂ}
    (hw : w = (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun i => (D.ν i : ℂ)) :
    D.stateIntegrand b u u' z * ∏ i, ∏' r : ℕ, (1 - Lq⁻¹ ^ r * exp (-LZ i)) =
      exp (ħ⁻¹ * ((π * I + ħ / 2) ^ 2 / 2 * (fun i => (D.f i : ℂ)) ⬝ᵥ w -
        (π * I + ħ / 2) * Z ⬝ᵥ w + Z ⬝ᵥ D.quadraticMatrix.mulVec Z / 2)) *
      (∏ i, ∏' r : ℕ, (1 - exp ħ ^ (r + 1) * exp (-Z i))) *
        ∏ i, exp (Z i) ^ u i * exp (LZ i) ^ u' i := by
  have h0 : b ≠ 0 := fun h => by simp [h] at hb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hLZ' (i : ι) : LZ i = 2 * π * b⁻¹ * z i := by
    rw [hLZ, hZ, hħ]
    field_simp
  have hZ' : Z = (2 * π * b) • z := funext fun i => by simp [hZ]
  set c : ℂ := I * (b + b⁻¹) / 2 with hc
  have key (i : ι) : faddeevPhiC b (c - z i) * ∏' r : ℕ, (1 - Lq⁻¹ ^ r * exp (-LZ i)) =
      ∏' r : ℕ, (1 - exp ħ ^ (r + 1) * exp (-Z i)) := by
    have him : |(c - z i).im| < (b + b⁻¹).re / 2 := by
      have : c.im = (b + b⁻¹).re / 2 := by
        rw [hc, show I * (b + b⁻¹) / 2 = I * ((b + b⁻¹) / 2) by ring, I_mul_im]
        simp
      rw [sub_im, this, abs_lt]
      constructor <;> linarith [(hz i).1, (hz i).2]
    have e1 : Lq⁻¹ = exp (-2 * π * I * b⁻¹ ^ 2) := by
      rw [hLq, ← exp_neg, hħ]
      congr 1
      field_simp
      rw [I_sq]
      ring
    have e2 : exp (-LZ i) = exp (2 * π * b⁻¹ * (c - z i - I / 2 * (b + b⁻¹))) := by
      rw [hLZ', hc]
      ring_nf
    have e3 : exp ħ * exp (-Z i) = exp (2 * π * b * (c - z i + I / 2 * (b + b⁻¹))) := by
      rw [hZ, hħ, ← exp_add, show 2 * π * b * (c - z i + I / 2 * (b + b⁻¹)) =
        2 * π * I * b ^ 2 + -(2 * π * b * z i) + 2 * π * I by rw [hc]; field_simp; ring,
        exp_add _ (2 * π * I), exp_two_pi_mul_I, mul_one]
    convert Checks.FaddeevProduct.faddeevPhiC_mul_tprod hb hb' him using 4 with r r
    · rw [e1, e2, mul_comm]
    · rw [pow_succ, mul_assoc, e3, hħ, mul_comm]
  have e4 : -π * I * (c ^ 2 * ∑ i, D.f i * w i - 2 * c * z ⬝ᵥ w +
      z ⬝ᵥ D.quadraticMatrix.mulVec z) = ħ⁻¹ * ((π * I + ħ / 2) ^ 2 / 2 *
        (fun i => (D.f i : ℂ)) ⬝ᵥ w - (π * I + ħ / 2) * Z ⬝ᵥ w +
          Z ⬝ᵥ D.quadraticMatrix.mulVec Z / 2) := by
    have h1 : c * b = I * (b ^ 2 + 1) / 2 := by
      rw [hc]
      field_simp
    have h2 : ħ ≠ 0 := by
      rw [hħ]
      simp [h0]
    rw [hZ', Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      eq_inv_mul_iff_mul_eq₀ h2, hħ]
    simp only [smul_eq_mul]
    change _ * (_ * (c ^ 2 * (fun i => (D.f i : ℂ)) ⬝ᵥ w - _ + _)) = _
    generalize (fun i => (D.f i : ℂ)) ⬝ᵥ w = s₁
    generalize z ⬝ᵥ w = s₂
    generalize z ⬝ᵥ D.quadraticMatrix.mulVec z = s₃
    linear_combination (-2 * π ^ 2 * I ^ 2 * (c * b + I * (b ^ 2 + 1) / 2) * s₁ +
      4 * π ^ 2 * I ^ 2 * b * s₂) * h1 + (-π ^ 2 * I ^ 2 * (1 + b ^ 2) ^ 2 / 2 * s₁ +
        2 * π ^ 2 * I * b * (1 + b ^ 2) * s₂ - 2 * π ^ 2 * b ^ 2 * s₃) * I_sq
  have e5 : exp (2 * π * ∑ i, (b * u i + b⁻¹ * u' i) * z i) =
      ∏ i, exp (Z i) ^ u i * exp (LZ i) ^ u' i := by
    rw [Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_int_mul, ← exp_int_mul, ← exp_add, hLZ', hZ]
    ring_nf
  simp only [stateIntegrand, ← hw, ← hc]
  rw [e4, e5, ← Finset.prod_congr rfl fun i _ => key i,
    Finset.prod_mul_distrib (f := fun i => faddeevPhiC b (c - z i))]
  ring

/-- **GGM's monomials.** The argument of Faddeev's function at the tetrahedron `i` is `c - z i`.  The
factor `exp (2π (λ b - μ b⁻¹) x)` of GGM's descendants, taken at these arguments, makes of the state
integrand, up to a factor without `z`, the one with `u = -λ` and `u' = μ`. -/
theorem stateIntegrand_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    (b : ℂ) (l m : ι → ℤ) : ∃ C : ℂ, C ≠ 0 ∧ ∀ z : ι → ℂ,
      D.stateIntegrand b 0 0 z *
        ∏ i, exp (2 * π * (l i * b - m i * b⁻¹) * (I * (b + b⁻¹) / 2 - z i)) =
      C * D.stateIntegrand b (-l) m z := by
  refine ⟨exp (∑ i, 2 * π * (l i * b - m i * b⁻¹) * (I * (b + b⁻¹) / 2)), exp_ne_zero _,
    fun z => ?_⟩
  have h : ∏ i, exp (2 * π * (l i * b - m i * b⁻¹) * (I * (b + b⁻¹) / 2 - z i)) =
      exp (∑ i, 2 * π * (l i * b - m i * b⁻¹) * (I * (b + b⁻¹) / 2)) *
        exp (2 * π * ∑ i, (b * (-l) i + b⁻¹ * m i) * z i) := by
    rw [← exp_sum, ← exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  rw [h]
  simp only [stateIntegrand, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, zero_mul,
    Finset.sum_const_zero, exp_zero, mul_one]
  ring

/-- **The symmetry** `b ↔ b⁻¹` exchanges the two kinds of monomials. -/
theorem stateIntegrand_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    {b : ℂ} (hb : 0 < b.re) (u u' : ι → ℤ) (z : ι → ℂ) :
    D.stateIntegrand b⁻¹ u' u z = D.stateIntegrand b u u' z := by
  simp only [stateIntegrand, inv_inv, add_comm b⁻¹ b, AndersenKashaev.faddeevPhiC_inv_of_re_pos hb]
  congr 3
  exact Finset.sum_congr rfl fun i _ => by ring

/-- So the state integral, its prefactor `b⁻³` removed, is the same at `b` and at `b⁻¹`. -/
theorem stateIntegral_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    {b : ℂ} (hb : 0 < b.re) (u u' : ι → ℤ) (η : ι → ℝ) :
    b⁻¹ ^ 3 * D.stateIntegral b⁻¹ u' u η = b ^ 3 * D.stateIntegral b u u' η := by
  have h0 : b ≠ 0 := fun h => by simp [h] at hb
  simp only [stateIntegral, stateIntegrand_inv D hb, mul_inv]
  rw [mul_assoc, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero 3 h0),
    mul_inv_cancel_left₀ (pow_ne_zero 3 (inv_ne_zero h0))]

/-- **The source's factors.** Put `ħ = 2πi b²` and `Z = 2πb z` again. Up to an 8th root of unity the
factors in front of the integral are those of DG's formula (SIM), which has
`(8π³ / (ħ³ det B))^(1/2)` in front of it and integrates over `dZ / (2πħ)^(N/2)`. -/
theorem stateIntegral_pow_eight {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    {b ħ : ℂ} (hb : b ≠ 0) (hħ : ħ = 2 * π * I * b ^ 2) (u u' : ι → ℤ) (η : ι → ℝ) :
    D.stateIntegral b u u' η ^ 8 = (8 * π ^ 3 / (ħ ^ 3 * D.B.det)) ^ 4 *
      ((2 * π * b) ^ Fintype.card ι *
        ∫ t : ι → ℝ, D.stateIntegrand b u u' fun i => t i + η i * I) ^ 8 /
          (2 * π * ħ) ^ (4 * Fintype.card ι) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : √|(D.B.det : ℝ)| ^ 8 = (D.B.det : ℝ) ^ 4 := by
    rw [show 8 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (abs_nonneg _), Even.pow_abs (by decide)]
  have h2 : (2 * π * ħ) ^ (4 * Fintype.card ι) = ((2 * π * b) ^ Fintype.card ι) ^ 8 := by
    rw [← pow_mul, mul_comm _ 8, pow_mul, pow_mul, hħ]
    congr 1
    linear_combination (2 * π * b) ^ 8 * (I ^ 2 - 1) * I_sq
  have h3 : (ħ ^ 3) ^ 4 = (8 * π ^ 3) ^ 4 * (b ^ 3) ^ 8 := by
    rw [hħ]
    linear_combination (2 * π) ^ 12 * b ^ 24 * (I ^ 10 - I ^ 8 + I ^ 6 - I ^ 4 + I ^ 2 - 1) * I_sq
  rw [stateIntegral, mul_pow, mul_pow, inv_pow, mul_pow, ← ofReal_pow, h1, h2, div_pow,
    mul_pow (ħ ^ 3), h3, ofReal_pow, ofReal_intCast]
  generalize ∫ t : ι → ℝ, D.stateIntegrand b u u' _ = J
  field_simp

/-- **Another flattening** changes the state integral by DG's ambiguity, which is a factor
`exp (π² a / 6ħ + πi b / 4 + ħ c / 24)` with integers `a`, `b` and `c`. -/
theorem stateIntegral_flattening {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D D' : NeumannZagierDatum ι} (hA : D'.A = D.A) (hB : D'.B = D.B) (hν : D'.ν = D.ν) :
    ∃ k : ℤ, ∀ {b ħ : ℂ}, b ≠ 0 → ħ = 2 * π * I * b ^ 2 → ∀ (u u' : ι → ℤ) (η : ι → ℝ),
      D'.stateIntegral b u u' η = exp (π ^ 2 * (3 * k) / (6 * ħ) + π * I * (-2 * k) / 4 +
        ħ * (-3 * k) / 24) * D.stateIntegral b u u' η := by
  by_cases hd : D.B.det = 0
  · exact ⟨0, fun _ _ u u' η => by simp [stateIntegral, hB, hd]⟩
  set Bc := D.B.map (Int.cast : ℤ → ℂ) with hBc
  set w : ι → ℂ := Bc⁻¹.mulVec fun i => (D.ν i : ℂ) with hw
  have hu : IsUnit Bc.det := by
    rw [isUnit_iff_ne_zero, show Bc.det = D.B.det from ((Int.castRingHom ℂ).map_det D.B).symm]
    exact_mod_cast hd
  have hQ : D.quadraticMatrix.IsSymm := by
    have h := (Sanity.isSymm_propagator D hd).1.sub
      (Matrix.isSymm_diagonal fun j => 1 / (1 - D.z j))
    rw [add_sub_cancel_right] at h
    simpa using h.neg
  have key (E : NeumannZagierDatum ι) (hA : E.A = D.A) (hB : E.B = D.B) (hν : E.ν = D.ν) :
      w = D.quadraticMatrix.mulVec (fun i => (E.f i : ℂ)) + fun i => (E.f'' i : ℂ) := by
    have h : (fun i => (D.ν i : ℂ)) = (D.A.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (E.f i : ℂ)) +
        Bc.mulVec fun i => (E.f'' i : ℂ) := funext fun i => by
      rw [← hν, ← E.flattening, hA, hB]
      simp [Matrix.mulVec, dotProduct, hBc]
    rw [hw, h, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℂ) = ∑ i, D.f i * w i - ∑ i, D'.f i * w i := by
    refine ⟨∑ i, (D.f i * D'.f'' i - D'.f i * D.f'' i), ?_⟩
    have h1 : ∑ i, D.f i * w i = _ := (congrArg ((fun i => (D.f i : ℂ)) ⬝ᵥ ·)
      (key D' hA hB hν)).trans (dotProduct_add _ _ _)
    have h2 : ∑ i, D'.f i * w i = _ := (congrArg ((fun i => (D'.f i : ℂ)) ⬝ᵥ ·)
      (key D rfl rfl rfl)).trans (dotProduct_add _ _ _)
    rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm,
      add_sub_add_left_eq_sub]
    simp [dotProduct, Finset.sum_sub_distrib]
  refine ⟨k, fun {b ħ} hb hħ u u' η => ?_⟩
  have h (z : ι → ℂ) : D'.stateIntegrand b u u' z = exp (π ^ 2 * (3 * k) / (6 * ħ) +
      π * I * (-2 * k) / 4 + ħ * (-3 * k) / 24) * D.stateIntegrand b u u' z := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [stateIntegrand, hB, hν, ← hBc, ← hw, show D'.quadraticMatrix = D.quadraticMatrix by
      rw [quadraticMatrix, quadraticMatrix, hA, hB]]
    rw [hk]
    generalize ∑ i, D.f i * w i = s
    generalize ∑ i, D'.f i * w i = s'
    generalize 2 * (I * (b + b⁻¹) / 2) * z ⬝ᵥ w = x
    generalize z ⬝ᵥ D.quadraticMatrix.mulVec z = y
    have h1 : π ^ 2 * (3 * (s - s')) / (6 * ħ) = -(π * I * (s - s') / 4 * b⁻¹ ^ 2) := by
      rw [hħ]
      field_simp
      linear_combination 12 * (s - s') * I_sq
    have h2 : -π * I * ((I * (b + b⁻¹) / 2) ^ 2 * s' - x + y) =
        π ^ 2 * (3 * (s - s')) / (6 * ħ) + π * I * (-2 * (s - s')) / 4 + ħ * (-3 * (s - s')) / 24 +
          -π * I * ((I * (b + b⁻¹) / 2) ^ 2 * s - x + y) := by
      rw [h1, hħ]
      linear_combination π * I * (s - s') / 4 * (b + b⁻¹) ^ 2 * I_sq -
        π * I * (s - s') / 2 * mul_inv_cancel₀ hb
    rw [h2, exp_add]
    ring
  simp only [stateIntegral, h, integral_const_mul, hB]
  ring

/-- **The state integral does not see the choice of quads**, up to the factors that DG leave open.
The quad of the tetrahedron `i` is turned. The heights `η` and `θ` are the angles of an angle
structure. -/
theorem stateIntegral_turned {ι : Type*} [Fintype ι] [DecidableEq ι] {D D' : NeumannZagierDatum ι}
    {i : ι} (hA : D'.A = D.A.updateCol i fun r => D.B r i - D.A r i)
    (hB : D'.B = D.B.updateCol i fun r => -D.A r i) (hν : D'.ν = fun r => D.ν r - D.A r i)
    (hf : D'.f = Function.update D.f i (D.f'' i)) (hdet : D.B.det ≠ 0) (hdet' : D'.B.det ≠ 0) :
    ∃ k l m : ℤ, ∀ b ħ : ℂ, 0 < b.re → ħ = 2 * π * I * b ^ 2 → ∀ η θ : ι → ℝ,
      (∀ j, 0 < η j ∧ 0 < θ j ∧ η j + θ j < (b + b⁻¹).re / 2) →
      (∀ r, ∑ j, (D.A r j * η j + D.B r j * θ j) = D.ν r * ((b + b⁻¹).re / 2)) →
        D.stateIntegral b 0 0 η = exp (π ^ 2 / (6 * ħ) * k + π * I / 4 * l + ħ / 24 * m) *
          D'.stateIntegral b 0 0 (Function.update η i (θ i)) := by
  obtain ⟨k, l, m, h⟩ :=
    StatementNotions.StateIntegral.exists_stateIntegral_turned hA hB hν hf hdet hdet'
  exact ⟨k, l, m, fun b ħ hb hħ η θ h1 h2 => h b ħ hb hħ η θ h1 h2 _ _
    (StatementNotions.StateIntegral.integrand_eq D hdet b)
    (StatementNotions.StateIntegral.integrand_eq D' hdet' b)⟩

/-- The default outside the source's domain. -/
theorem stateIntegral_default {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    (b : ℂ) (u u' : ι → ℤ) (η : ι → ℝ) :
    (D.B.det = 0 → D.stateIntegral b u u' η = 0) ∧ D.stateIntegral 0 u u' η = 0 :=
  ⟨fun h => by simp [stateIntegral, h], by simp [stateIntegral]⟩

/-- **The source's value:** the state integral of the figure-eight knot at `b = 1` is
`(e ^ (V / 2π) - e ^ (-V / 2π)) / √3` up to an 8th root of unity, where `V` is the volume. -/
theorem stateIntegral_figureEight_one {D : NeumannZagierDatum (Fin 2)} (hA : D.A = !![2, 2; 1, 1])
    (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1]) {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i)
    (h : η 0 + η 1 < 1) :
    D.stateIntegral 1 0 0 η = exp (π * I * (D.f 0 + D.f 1 + 3 / 4)) *
      (((Real.exp (Hyperbolic.figureEightVolume 0 / (2 * π)) -
        Real.exp (-(Hyperbolic.figureEightVolume 0 / (2 * π)))) / √3 : ℝ) : ℂ) := by
  have h1 := StatementNotions.StateIntegral.stateIntegrand_eq hA hB hν 1 0 0
  simp only [zero_smul, Int.cast_zero, zero_mul, add_zero] at h1
  refine (StatementNotions.StateIntegral.integral_figureEight_one hB hη h h1).trans ?_
  rw [Real.sinh_eq]
  congr 2
  ring

/-- **The square root of `det B`:** `sisterPair` belongs to the sister of the figure-eight knot
complement, which has the same volume `V`, and has `det B = -2`.  Its state integral at `b = 1` is
`(e ^ (V / 2π) - e ^ (-V / 2π)) / √6` up to an 8th root of unity. -/
theorem stateIntegral_sister_one {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (h : η 0 + η 1 < 1) :
    sisterPair.stateIntegral 1 0 0 η = exp (3 * π * I / 4) *
      (((Real.exp (Hyperbolic.figureEightVolume 0 / (2 * π)) -
        Real.exp (-(Hyperbolic.figureEightVolume 0 / (2 * π)))) / √6 : ℝ) : ℂ) := by
  refine (StatementNotions.StateIntegral.integral_sister_one hη h
    (StatementNotions.StateIntegral.integrand_sister 1)).trans ?_
  rw [Real.sinh_eq]
  congr 2
  ring

/-- The same for the longitude: with it in place of the meridian the matrices of the figure-eight
triangulation have `det B = -2`, and the value is `(5 - √5) / (10 √2)` up to a root of unity. -/
theorem stateIntegral_longitude_one {D : NeumannZagierDatum (Fin 2)} (hA : D.A = !![2, 2; 2, -2])
    (hB : D.B = !![1, 1; 1, -1]) (hν : D.ν = ![2, 0]) {η : Fin 2 → ℝ}
    (hη : ∀ i, 0 < η i ∧ η i < 1 / 2) :
    D.stateIntegral 1 0 0 η =
      exp (π * I * (D.f 0 + D.f 1 + 1 / 2)) * ((5 - √5) / (10 * √2) : ℝ) := by
  have h : |(D.B.det : ℝ)| = 2 := by
    rw [hB]
    norm_num [Matrix.det_fin_two]
  rw [stateIntegral, h]
  refine (congrArg (((1 : ℂ) ^ 3 * (√2 : ℝ))⁻¹ * ·)
    (StatementNotions.StateIntegral.integral_longitude_one
      (StatementNotions.StateIntegral.integrand_longitude hA hB hν) hη)).trans ?_
  push_cast
  field_simp

/-! ### The factorisation -/

section HasFactorization

open Filter QDifference.Sanity StatementNotions.StateIntegral Topology

/-- **Example:** the state integral of Dimofte and Garoufalidis's gluing matrices of the
figure-eight knot factorises through GGM's matrix, for every flattening. -/
theorem hasFactorization_figureEight {D : NeumannZagierDatum (Fin 2)} (hA : D.A = !![2, 2; 1, 1])
    (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1]) {W : Fin 2 → ℂ → ℤ → ℂ}
    (hW : IsFigureEightMatrix W) : D.HasFactorization ![-1, 0] W :=
  StatementNotions.StateIntegral.hasFactorization_figureEight hA hB hν hW

/-- GGM's matrix of the figure-eight knot, a fundamental matrix of their q-difference equation. -/
theorem hasFactorization_figureEightMatrix :
    figureEightDG.HasFactorization ![-1, 0] figureEightMatrix :=
  hasFactorization_figureEight rfl rfl rfl fun q m =>
    ⟨fun h => by simp [figureEightMatrix, h, figureEightPair],
      fun h => by simp [figureEightMatrix, h.not_gt, figureEightPair]⟩

/-- **The source's formula** with its constants: the state integral of the figure-eight knot in the
columns of GGM's matrix at `q = exp (2πi b²)` and at `p = exp (2πi b⁻²)`. -/
theorem stateIntegral_figureEightDG {W : Fin 2 → ℂ → ℤ → ℂ} (hW : IsFigureEightMatrix W)
    {b q p : ℂ} (hb : 0 < b.re) (him : b.im ≠ 0) (hq : q = exp (2 * π * I * b ^ 2))
    (hp : p = exp (2 * π * I * b⁻¹ ^ 2)) {m n : ℤ} {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i)
    (h : Integrable fun t : Fin 2 → ℝ => figureEightDG.stateIntegrand b (m • ![-1, 0])
      (n • ![-1, 0]) fun i => t i + η i * I) :
    figureEightDG.stateIntegral b (m • ![-1, 0]) (n • ![-1, 0]) η = -(I / 2) * exp (-π * I / 4) *
      (b⁻¹ ^ 2 * W 1 q m * W 0 p n + b⁻¹ ^ 4 * W 0 q m * W 1 p n) := by
  rw [stateIntegral_figureEight rfl rfl rfl hW hb him m n hη h, hq, hp]
  norm_num [figureEightDG]

/-- **Non-example:** the series are rational, inside the unit circle and outside. -/
theorem not_hasFactorization_sqrt_two (D : NeumannZagierDatum (Fin 2)) {W : Fin 2 → ℂ → ℤ → ℂ}
    (hW : IsFigureEightMatrix W) :
    ¬ D.HasFactorization ![-1, 0] (fun j q m => if ‖q‖ < 1 then √2 * W j q m else W j q m) ∧
      ¬ D.HasFactorization ![-1, 0] fun j q m => if ‖q‖ < 1 then W j q m else √2 * W j q m := by
  have h0 : 0 < ‖(2⁻¹ : ℂ)‖ := by norm_num
  have hlt : ‖(2⁻¹ : ℂ)‖ < 1 := by norm_num
  have hinv {q : ℂ} (h0 : 0 < ‖q‖) (hq : ‖q‖ < 1) : ¬ ‖q⁻¹‖ < 1 := by
    rw [norm_inv, not_lt]; exact (one_le_inv₀ h0).2 hq.le
  constructor
  · rintro ⟨-, h, -⟩
    have key (j : Fin 2) (m : ℤ) : W j 2⁻¹ m = 0 := by
      obtain ⟨_, f, _, hf⟩ := exists_hasSum_figureEight hW j m
      obtain ⟨_, g, _, hg⟩ := h j m
      exact eq_zero_of_irrational irrational_sqrt_two
        (fun q h0 hq => (hf q (norm_pos_iff.2 h0) hq).1)
        (fun q h0 hq => by simpa only [hq, if_true] using (hg q (norm_pos_iff.2 h0) hq).1)
        (norm_pos_iff.1 h0) hlt
    simpa [key] using hW.casoratian (q := 2⁻¹) (by norm_num) hlt.ne 0
  · rintro ⟨-, h, -⟩
    have key (j : Fin 2) (m : ℤ) : W j 2⁻¹⁻¹ m = 0 := by
      obtain ⟨_, _, f, hf⟩ := exists_hasSum_figureEight hW j m
      obtain ⟨_, _, g, hg⟩ := h j m
      exact eq_zero_of_irrational irrational_sqrt_two (F := fun q => W j q⁻¹ m)
        (fun q h0 hq => (hf q (norm_pos_iff.2 h0) hq).2)
        (fun q h0 hq => by
          simpa only [hinv (norm_pos_iff.2 h0) hq, if_false] using (hg q (norm_pos_iff.2 h0) hq).2)
        (norm_pos_iff.1 h0) hlt
    simpa only [key, mul_zero, sub_zero, zero_eq_mul, OfNat.ofNat_ne_zero] using
      (hW.casoratian (q := 2⁻¹⁻¹) (by norm_num) (by norm_num) 0).symm

/-- A factorisation of the descendants of the figure-eight knot at `b = (1 + i) / 3`, beside that in
the columns of GGM's matrix. -/
theorem exists_sum_eq_of_hasFactorization {D : NeumannZagierDatum (Fin 2)}
    (hA : D.A = !![2, 2; 1, 1]) (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1])
    {W : Fin 2 → ℂ → ℤ → ℂ} (hW : IsFigureEightMatrix W) {s : ℕ} {V : Fin s → ℂ → ℤ → ℂ}
    (h : D.HasFactorization ![-1, 0] V) :
    ∃ (q p : ℂ) (K : Matrix (Fin s) (Fin s) ℂ) (x y : ℂ), (q ≠ 0 ∧ ‖q‖ ≠ 1) ∧ (p ≠ 0 ∧ ‖p‖ ≠ 1) ∧
      K.det ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ ∀ m n : ℤ, |(m / 3 + 3 * n / 2 : ℝ)| < 11 / 12 →
        ∑ j, ∑ l, K j l * V j q m * V l p n =
          x * W 1 q m * W 0 p n + y * W 0 q m * W 1 p n := by
  obtain ⟨-, -, κ, c, C, e, hc, hC, h⟩ := h
  obtain ⟨b, hb1⟩ : ∃ b : ℂ, b = (1 + I) / 3 := ⟨_, rfl⟩
  have hinv : b⁻¹ = 3 * (1 - I) / 2 := inv_eq_of_mul_eq_one_right (by
    rw [hb1]; linear_combination (-1 / 2) * I_sq)
  have hb : 0 < b.re := by simp [hb1]
  have him : 0 < b.im := by simp [hb1]
  have hb0 : b ≠ 0 := ne_zero_of_re_pos hb
  have hw : (b + b⁻¹).re / 2 = 11 / 12 := by rw [hinv, hb1]; simp; norm_num
  obtain ⟨hq, hp⟩ := norm_nomes hb him
  obtain ⟨-, hform⟩ := h b hb him.ne'
  set E := C * exp (π * I * e * (b ^ 2 + b⁻¹ ^ 2))
  set X := -(I / 2) * exp (π * I * (2 * (D.f 0 + D.f 1) - 3) / 4) *
    exp (π * I * ((D.f 0 + D.f 1 - 1) / 4) * (b ^ 2 + b⁻¹ ^ 2))
  have hE : E ≠ 0 := mul_ne_zero hC (exp_ne_zero _)
  have hX : X ≠ 0 := by simp [X, exp_ne_zero]
  refine ⟨_, _, Matrix.diagonal (fun j => E * b ^ κ j) * c.map (algebraMap ℚ ℂ), X * b⁻¹ ^ 2,
    X * b⁻¹ ^ 4, ⟨exp_ne_zero _, hq.ne⟩, ⟨exp_ne_zero _, hp.ne'⟩, ?_, by simp [hX, hb0],
    by simp [hX, hb0], fun m n hmn => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero hE (zpow_ne_zero _ hb0))
      ((map_ne_zero _).2 hc)
  · obtain ⟨η, hη, h1, h2, h3⟩ := exists_heights hmn
    have hl : (m * b + n * b⁻¹).re = (m / 3 + 3 * n / 2 : ℝ) := by rw [hinv, hb1]; simp; ring
    have h4 := integrable_figureEight (stateIntegrand_eq hA hB hν b m n) hb hη
      (by rwa [hl]) (by rwa [hw]) (by rwa [hl, hw])
    have h5 := (hform m n η hη h4).symm.trans
      (stateIntegral_figureEight hA hB hν hW hb him.ne' m n hη h4)
    rw [Finset.mul_sum] at h5
    simp only [Finset.mul_sum] at h5
    simp only [Matrix.diagonal_mul, Matrix.map_apply, eq_ratCast]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_)
      (h5.trans ?_) <;> ring

/-- **Non-example:** no superfluous columns. -/
theorem not_hasFactorization_three {D : NeumannZagierDatum (Fin 2)} (hA : D.A = !![2, 2; 1, 1])
    (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1]) {W : Fin 2 → ℂ → ℤ → ℂ}
    (hW : IsFigureEightMatrix W) :
    ¬ D.HasFactorization ![-1, 0] ![W 0, W 1, fun _ _ => 1] := by
  intro h
  obtain ⟨q, p, K, x, y, hq, hp, hK, -, -, h⟩ :=
    exists_sum_eq_of_hasFactorization hA hB hν hW h
  have hrow (n m : ℤ)
      (hmn : ∀ k ∈ ({m - 1, m, m + 1} : Set ℤ), |(k / 3 + 3 * n / 2 : ℝ)| < 11 / 12) :
      K 2 0 * W 0 p n + K 2 1 * W 1 p n + K 2 2 = 0 :=
    (eq_zero_of_rows hW hq.1 hq.2 m
      (x := K 0 0 * W 0 p n + K 0 1 * W 1 p n + K 0 2 - y * W 1 p n)
      (y := K 1 0 * W 0 p n + K 1 1 * W 1 p n + K 1 2 - x * W 0 p n) fun k hk => by
        have h2 := h k n (hmn k hk)
        simp [Fin.sum_univ_three] at h2
        linear_combination h2).2.2
  have hcol := eq_zero_of_rows hW hp.1 hp.2 0 (x := K 2 0) (y := K 2 1) (z := K 2 2)
    fun n hn => by
      simp only [zero_sub, zero_add, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl
      · exact hrow _ 3 (by norm_num [abs_lt])
      · exact hrow _ 1 (by norm_num [abs_lt])
      · exact hrow _ (-3) (by norm_num [abs_lt])
  refine hK (Matrix.det_eq_zero_of_row_eq_zero 2 fun l => ?_)
  fin_cases l
  exacts [hcol.1, hcol.2.1, hcol.2.2]

/-- **Non-example:** the formula is asked for the inverses of the monomials as well, so the rows with
negative numbers may not be doubled. -/
theorem not_hasFactorization_negative {D : NeumannZagierDatum (Fin 2)} (hA : D.A = !![2, 2; 1, 1])
    (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1]) {W : Fin 2 → ℂ → ℤ → ℂ}
    (hW : IsFigureEightMatrix W) :
    ¬ D.HasFactorization ![-1, 0] fun j q m => if 0 ≤ m then W j q m else 2 * W j q m := by
  intro h
  obtain ⟨q, p, K, x, y, hq, hp, -, hx, hy, h⟩ :=
    exists_sum_eq_of_hasFactorization hA hB hν hW h
  have h0 := h 0 0 (by norm_num)
  have h1 := h 1 0 (by norm_num [abs_lt])
  have h2 := h (-1) 0 (by norm_num [abs_lt])
  have h3 := h (-2) 0 (by norm_num [abs_lt])
  simp [Fin.sum_univ_two] at h0 h1 h2 h3
  obtain ⟨a0, a1⟩ := eq_zero_of_linear
    (x := K 0 0 * W 0 p 0 + K 0 1 * W 1 p 0 - y * W 1 p 0)
    (y := K 1 0 * W 0 p 0 + K 1 1 * W 1 p 0 - x * W 0 p 0) (u' := W 0 q 1) (v' := W 1 q 1)
    (by linear_combination h0) (by linear_combination h1) (hW.casoratian hq.1 hq.2 0)
  obtain ⟨b0, b1⟩ := eq_zero_of_linear (x := y * W 1 p 0) (y := x * W 0 p 0)
    (u := W 0 q (-2)) (v := W 1 q (-2)) (u' := W 0 q (-1)) (v' := W 1 q (-1))
    (by linear_combination h3 - 2 * W 0 q (-2) * a0 - 2 * W 1 q (-2) * a1)
    (by linear_combination h2 - 2 * W 0 q (-1) * a0 - 2 * W 1 q (-1) * a1)
    (hW.casoratian hq.1 hq.2 (-2))
  have := hW.casoratian hp.1 hp.2 0
  rw [(mul_eq_zero.1 b0).resolve_left hy, (mul_eq_zero.1 b1).resolve_left hx] at this
  norm_num at this

/-- **Non-example:** the numbers `c j l` are the same for both half-planes, so the second column may
not be doubled outside the unit circle alone. -/
theorem not_hasFactorization_doubled {D : NeumannZagierDatum (Fin 2)} (hA : D.A = !![2, 2; 1, 1])
    (hB : D.B = !![1, 1; 1, 0]) (hν : D.ν = ![2, 1]) {W : Fin 2 → ℂ → ℤ → ℂ}
    (hW : IsFigureEightMatrix W) :
    ¬ D.HasFactorization ![-1, 0] fun j q m =>
      if ‖q‖ < 1 then W j q m else ((j : ℕ) + 1) * W j q m := by
  rintro ⟨-, -, κ, c, C, e, -, hC, h⟩
  have key (b : ℂ) (hb : 0 < b.re) (him : b.im ≠ 0) (h1 : 1 / 3 < normSq b) (h2 : normSq b < 1)
      (r : Matrix (Fin 2) (Fin 2) ℂ) (hr : ∀ j l m n, (if ‖exp (2 * π * I * b ^ 2)‖ < 1 then
          W j (exp (2 * π * I * b ^ 2)) m else ((j : ℕ) + 1) * W j (exp (2 * π * I * b ^ 2)) m) *
        (if ‖exp (2 * π * I * b⁻¹ ^ 2)‖ < 1 then W l (exp (2 * π * I * b⁻¹ ^ 2)) n else
          ((l : ℕ) + 1) * W l (exp (2 * π * I * b⁻¹ ^ 2)) n) = r j l *
        (W j (exp (2 * π * I * b ^ 2)) m * W l (exp (2 * π * I * b⁻¹ ^ 2)) n)) :
      c 1 0 ≠ 0 ∧ c 0 1 * b ^ κ 0 * r 0 1 = b⁻¹ ^ 2 * (c 1 0 * b ^ κ 1 * r 1 0) := by
    have hK := eq_of_integral_figureEight hB hW hb him h1 h2 (stateIntegrand_eq hA hB hν b)
      (K := Matrix.of fun j l => C * exp (π * I * e * (b ^ 2 + b⁻¹ ^ 2)) *
        (c j l * b ^ κ j * r j l)) fun m n η hη hint =>
      ((h b hb him).2 m n η hη hint).trans (by
        simp only [mul_assoc _ (ite _ _ _), hr, Finset.mul_sum, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring)
    have h01 := congrFun (congrFun hK 0) 1
    have h10 := congrFun (congrFun hK 1) 0
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h10
    have hE : C * exp (π * I * e * (b ^ 2 + b⁻¹ ^ 2)) ≠ 0 := mul_ne_zero hC (exp_ne_zero _)
    have hb0 : b ≠ 0 := ne_zero_of_re_pos hb
    refine ⟨fun h0 => ?_, mul_left_cancel₀ hE ?_⟩
    · rw [h0] at h10
      simp [hb0, exp_ne_zero] at h10
    · rw [h01, mul_left_comm, h10]
      ring
  obtain ⟨b, hb, him, hn⟩ : ∃ b : ℂ, 0 < b.re ∧ 0 < b.im ∧ normSq b = 5 / 8 :=
    ⟨(3 + I) / 4, by simp, by simp, by simp [normSq_apply]; norm_num⟩
  obtain ⟨h0, h1⟩ := key b hb him.ne' (by rw [hn]; norm_num) (by rw [hn]; norm_num)
    (Matrix.of fun _ l => ((l : ℕ) + 1)) fun j l m n => by
      rw [if_pos (norm_nomes hb him).1, if_neg (norm_nomes hb him).2.not_gt, Matrix.of_apply]
      ring
  have hb' : 0 < (starRingEnd ℂ b).re := by rwa [conj_re]
  have hout := norm_nomes (AndersenKashaev.inv_re_pos hb') (by
    rw [inv_im, conj_im, neg_neg]
    exact div_pos him (normSq_pos.2 (ne_zero_of_re_pos hb')))
  rw [inv_inv] at hout
  obtain ⟨-, h2⟩ := key (starRingEnd ℂ b) hb' (by rw [conj_im]; exact (neg_lt_zero.2 him).ne)
    (by rw [normSq_conj, hn]; norm_num) (by rw [normSq_conj, hn]; norm_num)
    (Matrix.of fun j _ => ((j : ℕ) + 1)) fun j l m n => by
      rw [if_neg hout.2.not_gt, if_pos hout.1, Matrix.of_apply]
      ring
  have h3 := congrArg (starRingEnd ℂ) h2
  simp at h1 h3
  norm_num at h1 h3
  have h4 : (b ^ 2)⁻¹ * b ^ κ 1 * c 1 0 = 0 := by linear_combination (h1 - 2 * h3) / 3
  have hb0 : b ≠ 0 := ne_zero_of_re_pos hb
  simp [hb0, h0, zpow_ne_zero] at h4

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- Where `det B = 0` the integrand converges absolutely on no plane, so the condition `det B ≠ 0`
of a factorisation follows from the others. -/
theorem not_integrable_of_det_eq_zero (h : D.B.det = 0) {b : ℂ} (hb : 0 < b.re) {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) :
    ¬ Integrable fun t : ι → ℝ => D.stateIntegrand b 0 0 fun i => t i + η i * I := by
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at h
  have hB : (D.B.map (Int.cast : ℤ → ℂ))⁻¹ = 0 := by
    refine Matrix.nonsing_inv_apply_not_isUnit _ ?_
    rw [← Int.cast_det, h]
    simp
  set c : ℂ := I * (b + b⁻¹) / 2 with hc
  have hf (t : ι → ℝ) : D.stateIntegrand b 0 0 (fun i => t i + η i * I) =
      ∏ i, faddeevPhiC b (c - (t i + η i * I)) := by
    simp [stateIntegrand, quadraticMatrix, hB, hc]
  have hlim (i : ι) : ∀ᶠ t : ℝ in atTop, 1 / 2 ≤ ‖faddeevPhiC b (c - (t + η i * I))‖ := by
    have h1 := (StatementNotions.StateIntegral.tendsto_faddeevPhiC_atBot hb (e := c - η i * I)
      (by
        rw [hc, show I * (b + b⁻¹) / 2 = I * ((b + b⁻¹) / 2) by ring, sub_im, I_mul_im]
        simpa [AndersenKashaev.width] using hη i)).comp tendsto_neg_atTop_atBot
    have h2 := h1.norm.eventually_const_le (u := 1 / 2) (by norm_num)
    filter_upwards [h2] with t ht
    refine ht.trans_eq ?_
    simp only [Function.comp]
    congr 2
    push_cast
    ring
  choose T hT using fun i => eventually_atTop.1 (hlim i)
  intro hint
  have hfin := hint.measure_norm_ge_lt_top (ε := (1 / 2) ^ Fintype.card ι) (by positivity)
  have hsub : Set.pi Set.univ (fun i => Set.Ici (T i)) ⊆ {t : ι → ℝ | (1 / 2) ^ Fintype.card ι ≤
      ‖D.stateIntegrand b 0 0 fun i => t i + η i * I‖} := fun t ht => by
    rw [Set.mem_ofPred_eq, hf, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by norm_num) fun i _ => hT i _ (ht i (Set.mem_univ i))
  refine (measure_mono hsub).not_gt (hfin.trans_eq ?_)
  rw [volume_pi_pi]
  simp

/-- On the unit circle the labels `m v`, `-m v` multiply the integrand by a character. -/
theorem stateIntegrand_circle {b : ℂ} (hb : ‖b‖ = 1) (v : ι → ℤ) (m : ℤ) (η t : ι → ℝ) :
    D.stateIntegrand b (m • v) (-m • v) (fun i => t i + η i * I) =
      Real.exp (-(4 * π * b.im * m * ∑ i, v i * η i)) *
        (exp (4 * π * b.im * m * (∑ i, v i * t i : ℝ) * I) *
          D.stateIntegrand b 0 0 fun i => t i + η i * I) := by
  have hinv : b⁻¹ = (starRingEnd ℂ) b := by
    rw [inv_def, normSq_eq_norm_sq, hb]; simp
  have hsub : b - b⁻¹ = 2 * b.im * I := by
    rw [hinv, sub_conj]; push_cast; ring
  simp only [stateIntegrand]
  have hsum : (2 * π * ∑ i, (b * ((m • v) i : ℤ) + b⁻¹ * ((-m • v) i : ℤ)) *
      ((t i : ℂ) + η i * I)) =
      -(4 * π * b.im * m * ∑ i, v i * η i : ℝ) +
        4 * π * b.im * m * (∑ i, v i * t i : ℝ) * I := by
    push_cast
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    linear_combination (2 * π * m * v i * (t i + η i * I)) * hsub +
      4 * π * b.im * m * v i * η i * I_sq
  rw [hsum, exp_add]
  simp
  ring

/-- On the unit circle the descendants with labels `m v`, `-m v` tend to `0` for `m → ∞` or for
`m → -∞` (Riemann–Lebesgue). -/
theorem exists_tendsto_stateIntegral_zero {b : ℂ} (hb : ‖b‖ = 1) (him : b.im ≠ 0) {v : ι → ℤ}
    (hv : v ≠ 0) (η : ι → ℝ) :
    ∃ s : ℤ, Tendsto (fun k : ℕ => D.stateIntegral b ((s * k) • v) (-(s * k) • v) η)
      atTop (𝓝 0) := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℤ, s ≠ 0 ∧ 0 ≤ b.im * s * ∑ i, v i * η i := by
    rcases le_total 0 (b.im * ∑ i, v i * η i) with h | h
    · exact ⟨1, one_ne_zero, by simpa using h⟩
    · exact ⟨-1, by simp, by push_cast; linarith⟩
  refine ⟨s, ?_⟩
  set L : StrongDual ℝ (ι → ℝ) := ∑ i, (v i : ℝ) • ContinuousLinearMap.proj i with hL
  have hLt : ∀ t, L t = ∑ i, v i * t i := fun t => by simp [hL]
  have hL0 : L ≠ 0 := fun h => hv (funext fun i => by
    have := hLt (Pi.single i 1)
    rw [h] at this
    simpa [Pi.single_apply] using this.symm)
  have hw : Tendsto (fun k : ℕ => (-(2 * b.im * s * k)) • L) atTop
      (cocompact (StrongDual ℝ (ι → ℝ))) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h : ∀ k : ℕ, ‖(-(2 * b.im * s * k)) • L‖ = k * (‖2 * b.im * (s : ℝ)‖ * ‖L‖) := fun k => by
      rw [norm_smul, norm_neg, norm_mul, Real.norm_natCast]; ring
    simp only [h]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (norm_pos_iff.2 (mul_ne_zero
      (mul_ne_zero two_ne_zero him) (Int.cast_ne_zero.2 hs0))) (norm_pos_iff.2 hL0))
  have key := (tendsto_integral_exp_smul_cocompact (fun t : ι → ℝ =>
    D.stateIntegrand b 0 0 fun i => t i + η i * I) volume).comp hw
  have key' := key.norm.const_mul ‖(b ^ 3 * √|(D.B.det : ℝ)| : ℂ)⁻¹‖
  rw [norm_zero, mul_zero] at key'
  refine squeeze_zero_norm (fun k => ?_) key'
  rw [stateIntegral, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [stateIntegrand_circle D hb, integral_const_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_eq ?_
  · rw [norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
    have := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * π) hs) (Nat.cast_nonneg (α := ℝ) k)
    push_cast
    linarith
  · congr 2
    funext t
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 2
    rw [smul_apply, hLt, smul_eq_mul]
    push_cast
    ring

/-- On the unit circle the labels `m v`, `-m v` keep absolute convergence. -/
theorem integrable_stateIntegrand_circle {b : ℂ} (hb : ‖b‖ = 1) (v : ι → ℤ) (m : ℤ) {η : ι → ℝ}
    (h : Integrable fun t : ι → ℝ => D.stateIntegrand b 0 0 fun i => t i + η i * I) :
    Integrable fun t : ι → ℝ =>
      D.stateIntegrand b (m • v) (-m • v) fun i => t i + η i * I := by
  simp only [stateIntegrand_circle D hb]
  refine Integrable.const_mul (h.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop) |>.mul
    h.aestronglyMeasurable) (ae_of_all _ fun t => ?_)) _
  rw [Pi.mul_apply, norm_mul, show (4 * π * b.im * m * (∑ i, v i * t i : ℝ) * I : ℂ) =
    ((4 * π * b.im * m * ∑ i, v i * t i : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

/-- **Non-example:** no descendants factorise through a constant function, the solution of
`y (m + 1) = y m`. -/
theorem not_hasFactorization_one {v : ι → ℤ} (hv : v ≠ 0) :
    ¬ D.HasFactorization v fun (_ : Fin 1) _ _ => 1 := by
  rintro ⟨-, -, κ, c, C, e, hc, hC, h⟩
  have hn : ‖exp ((π / 4 : ℝ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have hre : 0 < (exp ((π / 4 : ℝ) * I)).re := by
    rw [exp_ofReal_mul_I_re, Real.cos_pi_div_four]; positivity
  have him : (exp ((π / 4 : ℝ) * I)).im ≠ 0 := by
    rw [exp_ofReal_mul_I_im, Real.sin_pi_div_four]; positivity
  set b := exp ((π / 4 : ℝ) * I)
  obtain ⟨⟨η, hη, hint⟩, hform⟩ := h b hre him
  obtain ⟨s, hs⟩ := exists_tendsto_stateIntegral_zero D hn him hv η
  have hconst : ∀ k : ℕ, _ := fun k : ℕ => hform (s * k) (-(s * k)) η hη
    (integrable_stateIntegrand_circle D hn v (s * k) (by simpa using hint))
  simp only [hconst] at hs
  have h0 := tendsto_nhds_unique hs tendsto_const_nhds
  have hb : b ^ κ 0 ≠ 0 := zpow_ne_zero _ (exp_ne_zero _)
  have hc' : c 0 0 ≠ 0 := by simpa using hc
  simp [hC, exp_ne_zero, hc', hb] at h0

end HasFactorization

end NeumannZagierDatum.DescendantTests

end
