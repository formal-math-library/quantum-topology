/-
Tests of the tetrahedral weight, the constraint measure and the partition function.
-/
import Canon.QuantumTeichmuller.OrderedTriangulation.Sanity
import Canon.Lemmas.Supplements.QuantumTeichmuller.Tempered
import Canon.Lemmas.FurtherNotions.TrefoilComplement.BalancedLimit
import Canon.Lemmas.QuantumTeichmuller.Convergence
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.DeltaFactor
import Canon.Lemmas.QuantumTeichmuller.FigureEightIntegral
import Canon.Lemmas.QuantumTeichmuller.FourierDelta
import Canon.Lemmas.QuantumTeichmuller.NegativeTetrahedron
import Canon.QuantumTeichmuller.PartitionFunction
import Canon.StateIntegral.ComplexDilogarithm.Sanity
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Nondegenerate
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure
import Canon.Lemmas.StateIntegral.BetaKappa
import Canon.Lemmas.StateIntegral.UnitLine
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tests of the partition function of the Teichmüller TQFT

Values and moduli of the tetrahedral weight at `b = 1`, the independence of the constraint
measure of the section used to define it, its values on the tetrahedron and on the
H-triangulation of the trefoil, the closed formula of Andersen and Kashaev for the partition
function of the latter, and their convergent and divergent examples.  The complements of the trefoil
and of the figure-eight knot converge absolutely at every shape, that of the trefoil has their limit
in the balanced case, and admissibility in the sense of p.9, the absence of 2-cycles, gives the
independence of the delta factors and the convergence. Where the partition function converges it is
a tempered distribution.
-/

noncomputable section

open MeasureTheory Complex StateIntegral.ComplexDilogarithmSanity TuraevViro
open scoped SchwartzMap ComplexConjugate

namespace QuantumTeichmuller

/-! ## The tetrahedral weight -/

/-- A negative tetrahedron has the complex conjugate factor. -/
theorem tetrahedralFactor_neg (b : ℂ) (α₁ α₃ : ℝ) (x : Fin 4 → ℝ) :
    tetrahedralFactor b (-1) α₁ α₃ x = conj (tetrahedralFactor b 1 α₁ α₃ x) := by
  simp [tetrahedralFactor, show ((-1 : ℤˣ) ≠ 1) by decide]

/-- At `b = 1`, `α₁ = 1`, `α₃ = 0` the phase of the constant cancels the value of `Φ₁` at the
origin. -/
theorem tetrahedralFactor_unit (s : ℝ) : tetrahedralFactor 1 1 1 0 ![s, 0, 0, 0] = 1 := by
  simp only [tetrahedralFactor, if_true, Matrix.cons_val]
  norm_num
  rw [faddeevPhiC_one_zero, ← exp_sub]
  convert exp_zero using 2
  push_cast
  ring

/-- The factor depends on `x₂`, `x₃` through their difference only and not on `x₁`. -/
theorem tetrahedralFactor_translate (b : ℂ) (ε : ℤˣ) (α₁ α₃ x₀ x₁ x₂ x₃ c d : ℝ) :
    tetrahedralFactor b ε α₁ α₃ ![x₀, x₁ + c, x₂ + d, x₃ + d] =
      tetrahedralFactor b ε α₁ α₃ ![x₀, x₁, x₂, x₃] := by
  simp [tetrahedralFactor]

/-- A translation of `x₀` multiplies the positive factor by a phase. -/
theorem tetrahedralFactor_translate_zero (b : ℂ) (α₁ α₃ x₀ x₁ x₂ x₃ s : ℝ) :
    tetrahedralFactor b 1 α₁ α₃ ![x₀ + s, x₁, x₂, x₃] =
      exp (2 * Real.pi * I * (x₃ - x₂) * s) *
        tetrahedralFactor b 1 α₁ α₃ ![x₀, x₁, x₂, x₃] := by
  simp only [tetrahedralFactor, if_true, Matrix.cons_val, mul_div_assoc']
  rw [← exp_add]
  push_cast
  ring_nf

/-- At `b = 1` and `α₁ = 1/2` the factor of either sign has squared modulus
`exp (4π α₃ u) / (1 + exp (2π u))` with `u = x₃ - x₂`: it decays at both ends for
`0 < α₃ < 1/2`. -/
theorem sq_norm_tetrahedralFactor_half (ε : ℤˣ) (α₃ : ℝ) (x : Fin 4 → ℝ) :
    ‖tetrahedralFactor 1 ε (1 / 2) α₃ x‖ ^ 2 =
      Real.exp (4 * Real.pi * α₃ * (x 3 - x 2)) / (1 + Real.exp (2 * Real.pi * (x 3 - x 2))) := by
  have h : ∀ (p : Prop) [Decidable p] (z : ℂ), ‖if p then z else conj z‖ = ‖z‖ := fun p _ z => by
    split <;> simp
  rw [tetrahedralFactor, h, norm_div, div_pow]
  have harg : ((x 3 : ℝ) : ℂ) - x 2 + (1 - ((1 / 2 : ℝ) : ℂ)) * (1 + 1⁻¹) / (2 * I) =
      ((x 3 - x 2 : ℝ) : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> norm_num
  rw [harg, ← Complex.ofReal_one, faddeevPhiC_ofReal one_pos,
    StateIntegral.sq_norm_faddeevPhi_one_neg_half, norm_exp, sq, ← Real.exp_add]
  congr 2
  norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq]
  ring

/-- At `b = 1` the factor of the tetrahedron with angles `π/2, π/4, π/4` decays like
`exp (-π |x₃ - x₂| / 2)`. -/
theorem norm_tetrahedralFactor_le (ε : ℤˣ) (x : Fin 4 → ℝ) :
    ‖tetrahedralFactor 1 ε (1 / 2) (1 / 4) x‖ ^ 2 ≤ Real.exp (-(Real.pi * |x 3 - x 2|)) := by
  rw [sq_norm_tetrahedralFactor_half, div_le_iff₀ (by positivity)]
  rcases le_or_gt 0 (x 3 - x 2) with h | h
  · rw [abs_of_nonneg h, mul_add, mul_one, ← Real.exp_add]
    exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
  · rw [abs_of_neg h, mul_add, mul_one]
    exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) (by positivity)

/-! ## The weight as a distribution -/

/-- The weight lives on the hyperplane of its delta factor: a test function that vanishes where
`x₁ = x₀ + x₂` pairs to zero. -/
theorem tetrahedralWeight_support (b : ℂ) (ε : ℤˣ) (α₁ α₃ : ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (h : ∀ x : Fin 4 → ℝ, x 1 = x 0 + x 2 → φ x = 0) :
    tetrahedralWeight b ε α₁ α₃ φ = 0 :=
  (tetrahedralWeight_eq_integral b ε α₁ α₃ φ).trans <|
    integral_eq_zero_of_ae <| Filter.Eventually.of_forall fun y => by
      simp [h ![y 0, y 0 + y 1, y 1, y 2] (by simp)]

/-- The delta factor: translates along `x₁` of the hyperplane make up Lebesgue measure, so a
cube of the hyperplane has measure one and the hyperplane carries it. -/
theorem deltaFactor_values :
    (∀ᵐ x ∂deltaFactor, x 1 = x 0 + x 2) ∧
      deltaFactor {x | x 0 ∈ Set.Icc 0 1 ∧ x 2 ∈ Set.Icc 0 1 ∧ x 3 ∈ Set.Icc 0 1} = 1 := by
  have he := isClosedEmbedding_deltaFactorMap.measurableEmbedding
  refine ⟨(he.ae_map_iff).2 (.of_forall fun y => by simp), ?_⟩
  rw [deltaFactor, he.map_apply]
  have : (fun y : Fin 3 → ℝ => ![y 0, y 0 + y 1, y 1, y 2]) ⁻¹'
      {x | x 0 ∈ Set.Icc 0 1 ∧ x 2 ∈ Set.Icc 0 1 ∧ x 3 ∈ Set.Icc 0 1} =
      Set.univ.pi fun _ => Set.Icc 0 1 := by
    ext y
    simp [Pi.le_def, Fin.forall_fin_succ]
    tauto
  rw [this, volume_pi_pi]
  simp

/-- The opposite sign has the complex conjugate distribution. -/
theorem tetrahedralWeight_neg (b : ℂ) (α₁ α₃ : ℝ) (φ : (Fin 4 → ℝ) → ℂ) :
    tetrahedralWeight b (-1) α₁ α₃ φ = conj (tetrahedralWeight b 1 α₁ α₃ fun x => conj (φ x)) := by
  rw [tetrahedralWeight, tetrahedralWeight, ← integral_conj]
  simp [tetrahedralFactor_neg]

/-- For a parameter of `ℏ > 0`, on the unit circle included, a negative tetrahedron has the weight
with `Φ_b` in the numerator, at the conjugate argument: conjugation inverts `Φ_b`. -/
theorem tetrahedralFactor_neg_value {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {α₁ : ℝ} (h₀ : 0 < α₁) (h₂ : α₁ < 2) (α₃ : ℝ) (x : Fin 4 → ℝ) :
    tetrahedralFactor b (-1) α₁ α₃ x =
      let ħ : ℂ := ((Q : ℂ) ^ 2)⁻¹
      let φ : ℂ := α₁ * α₃ + (α₁ - α₃) / 3 - (2 * ħ + 1) / 6
      exp (-(2 * Real.pi * I * (x 3 - x 2) * (x 0 - α₃ * Q / (2 * I))) -
          Real.pi * I * φ / (4 * ħ)) *
        faddeevPhiC b (x 3 - x 2 - (1 - α₁) * Q / (2 * I)) :=
  tetrahedralFactor_neg_one_eq hQ hb h₀ h₂ α₃ x

/-- A translation of the test function along `x₁ = x₀` multiplies it by the phase
`exp (-2πi (x₃ - x₂) s)`: the weight has `x₃ - x₂` as the momentum of `x₀`. -/
theorem tetrahedralWeight_translate_zero (b : ℂ) (α₁ α₃ s : ℝ) (φ : (Fin 4 → ℝ) → ℂ) :
    tetrahedralWeight b 1 α₁ α₃ (fun x => φ ![x 0 + s, x 1 + s, x 2, x 3]) =
      tetrahedralWeight b 1 α₁ α₃
        fun x => exp (-(2 * Real.pi * I * (x 3 - x 2) * s)) * φ x := by
  simp only [tetrahedralWeight_eq_integral]
  rw [← integral_sub_right_eq_self _ (![s, 0, 0] : Fin 3 → ℝ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Pi.sub_apply, Matrix.cons_val, sub_zero, sub_add_cancel]
  have h : tetrahedralFactor b 1 α₁ α₃ ![y 0 - s, y 0 - s + y 1, y 1, y 2] =
      exp (-(2 * Real.pi * I * ((y 2 : ℝ) - y 1) * s)) *
        tetrahedralFactor b 1 α₁ α₃ ![y 0, y 0 + y 1, y 1, y 2] := by
    rw [sub_eq_add_neg, tetrahedralFactor_translate_zero]
    congr 1
    · congr 1; push_cast; ring
  rw [h, show y 0 - s + y 1 + s = y 0 + y 1 by ring]
  ring

/-- The weight is invariant under translations along `x₁ = x₂ = x₃`. -/
theorem tetrahedralWeight_translate (b : ℂ) (ε : ℤˣ) (α₁ α₃ d : ℝ) (φ : (Fin 4 → ℝ) → ℂ) :
    tetrahedralWeight b ε α₁ α₃ (fun x => φ ![x 0, x 1 + d, x 2 + d, x 3 + d]) =
      tetrahedralWeight b ε α₁ α₃ φ := by
  simp only [tetrahedralWeight_eq_integral]
  conv_rhs => rw [← integral_add_right_eq_self _ (![0, d, d] : Fin 3 → ℝ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [tetrahedralFactor, add_assoc]

/-- At `b = 1` the weight of the tetrahedron with angles `π/2, π/4, π/4` is at most the pairing
with `exp (-π |x₃ - x₂| / 2)` on `x₁ = x₀ + x₂`: it is tempered and decays in `x₃ - x₂`. -/
theorem norm_tetrahedralWeight_le (ε : ℤˣ) (φ : (Fin 4 → ℝ) → ℂ)
    (hφ : Integrable fun y : Fin 3 → ℝ => φ ![y 0, y 0 + y 1, y 1, y 2]) :
    ‖tetrahedralWeight 1 ε (1 / 2) (1 / 4) φ‖ ≤
      ∫ y : Fin 3 → ℝ, Real.exp (-(Real.pi * |y 2 - y 1| / 2)) *
        ‖φ ![y 0, y 0 + y 1, y 1, y 2]‖ := by
  rw [tetrahedralWeight_eq_integral]
  refine norm_integral_le_of_norm_le ?_ (.of_forall fun y => ?_)
  · refine hφ.norm.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      (c := 1) (.of_forall fun y => (Real.norm_eq_abs _).trans_le ?_)
    rw [Real.abs_exp]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (le_of_sq_le_sq
      ((norm_tetrahedralFactor_le ε _).trans_eq ?_) (Real.exp_nonneg _)) (norm_nonneg _)
    rw [sq, ← Real.exp_add]
    congr 1
    simp
    ring

open Classical in
/-- At `b = 1`, `α₁ = 1`, `α₃ = 0` the weight of small cubes about the origin has mean `1`: the
phase of the constant cancels `Φ₁(0)`. -/
theorem tetrahedralWeight_mean :
    ∀ η > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ‖tetrahedralWeight 1 1 1 0
          (fun x => if ![x 0, x 2, x 3] ∈ Metric.closedBall (0 : Fin 3 → ℝ) r then 1 else 0) -
        volume.real (Metric.closedBall (0 : Fin 3 → ℝ) r)‖ ≤
        η * volume.real (Metric.closedBall (0 : Fin 3 → ℝ) r) := by
  intro η hη
  set g : (Fin 3 → ℝ) → ℂ := fun y =>
    tetrahedralFactor 1 1 1 0 ![y 0, y 0 + y 1, y 1, y 2] with hg
  have hc : Continuous g := by
    have hΦ : ∀ z : ℂ, z.im = 0 → ContinuousAt (faddeevPhiC 1) z ∧ faddeevPhiC 1 z ≠ 0 := by
      intro z hz
      have him : |z.im| < (1 + (1 : ℝ)⁻¹) / 2 := by rw [hz]; norm_num
      rw [show faddeevPhiC 1 = faddeevPhi 1 from funext fun w => by
        rw [← Complex.ofReal_one, faddeevPhiC_ofReal one_pos]]
      exact ⟨(StateIntegral.differentiableAt_faddeevPhi one_pos him).continuousAt,
        StateIntegral.faddeevPhi_ne_zero one_pos him⟩
    refine continuous_iff_continuousAt.2 fun y => ?_
    simp only [hg, tetrahedralFactor, if_true, Matrix.cons_val]
    refine ContinuousAt.div (by fun_prop) (ContinuousAt.comp (g := faddeevPhiC 1) ?_ (by fun_prop))
      (hΦ _ (by simp)).2
    exact (hΦ _ (by simp)).1
  have h0 : g 0 = 1 := by simpa [hg] using tetrahedralFactor_unit 0
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (0 : Fin 3 → ℝ))) η hη
  refine ⟨δ, hδ, fun r _ hr => ?_⟩
  set B := Metric.closedBall (0 : Fin 3 → ℝ) r
  have hB : IsCompact B := isCompact_closedBall _ _
  have e : tetrahedralWeight 1 1 1 0
      (fun x => if ![x 0, x 2, x 3] ∈ B then 1 else 0) = ∫ y in B, g y := by
    rw [tetrahedralWeight_eq_integral, ← integral_indicator hB.measurableSet]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hy : ![y 0, y 1, y 2] = y := by ext i; fin_cases i <;> rfl
    simp [Set.indicator, hg, hy]
  have h1 : (volume.real B : ℂ) = ∫ _ in B, (1 : ℂ) := by simp [Complex.real_smul]
  rw [e, h1, ← integral_sub (hc.continuousOn.integrableOn_compact hB)
    (integrableOn_const hB.measure_lt_top.ne)]
  refine norm_setIntegral_le_of_norm_le_const hB.measure_lt_top fun y hy => ?_
  have hy' : dist y 0 < δ := (Metric.mem_closedBall.1 hy).trans_lt hr
  have := (hd hy').le
  rwa [h0, dist_eq_norm] at this

namespace OrderedTriangulation

/-! ## The constraint measure -/

variable {X : OrderedTriangulation}

/-- The value of the form of a tetrahedron: `x(∂₀t) - x(∂₁t) + x(∂₂t)`. -/
theorem faceForms_apply (x : X.Face → ℝ) (t : X.Tet) :
    X.faceForms x t = x (X.face t 0) - x (X.face t 1) + x (X.face t 2) := rfl

theorem faceForms_section (h : Function.Surjective X.faceForms) (u : X.Tet → ℝ) :
    X.faceForms (X.faceSection u) = u := by
  have := (X.faceForms.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 h)).choose_spec
  rw [faceSection, dif_pos h]
  exact LinearMap.congr_fun this u

/-- Adding a linear image of the forms that the forms annihilate preserves Lebesgue measure. -/
theorem measurePreserving_shear (N : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ)
    (hN : ∀ u, X.faceForms (N u) = 0) :
    MeasurePreserving (fun x => x + N (X.faceForms x)) (volume : Measure (X.Face → ℝ)) volume := by
  classical
  let T : (X.Face → ℝ) →ₗ[ℝ] X.Face → ℝ := LinearMap.id + N ∘ₗ X.faceForms
  have hdet : LinearMap.det T = 1 := by
    have h0 : X.faceForms ∘ₗ N = 0 := LinearMap.ext hN
    rw [← LinearMap.det_toMatrix', map_add, LinearMap.toMatrix'_id, LinearMap.toMatrix'_comp,
      Matrix.det_one_add_mul_comm, ← LinearMap.toMatrix'_comp, h0, map_zero, add_zero,
      Matrix.det_one]
  refine ⟨(T.continuous_of_finiteDimensional).measurable, ?_⟩
  show Measure.map T volume = volume
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]
  simp

/-- The constraint measure does not depend on the right inverse of the forms. -/
theorem constraintMeasure_eq (s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ)
    (hs : ∀ u, X.faceForms (s u) = u) :
    X.constraintMeasure = Measure.map (fun x => x - s (X.faceForms x))
      (volume.restrict (X.faceForms ⁻¹' Set.Icc 0 1)) := by
  have hsurj : Function.Surjective X.faceForms := fun u => ⟨s u, hs u⟩
  have hN : ∀ u, X.faceForms ((s - X.faceSection) u) = 0 := fun u => by
    simp [hs, faceForms_section hsurj]
  have hL : Measurable X.faceForms := X.faceForms.continuous_of_finiteDimensional.measurable
  have hp : Measurable fun x => x - s (X.faceForms x) :=
    measurable_id.sub (s.continuous_of_finiteDimensional.measurable.comp hL)
  have hT := (measurePreserving_shear _ hN).restrict_preimage
    (hL (measurableSet_Icc (a := (0 : X.Tet → ℝ)) (b := 1)))
  have hpre : (fun x => x + (s - X.faceSection) (X.faceForms x)) ⁻¹'
      (X.faceForms ⁻¹' Set.Icc 0 1) = X.faceForms ⁻¹' Set.Icc 0 1 := by
    ext x; simp [hs, faceForms_section hsurj]
  rw [hpre] at hT
  conv_rhs => rw [← hT.map_eq, Measure.map_map hp hT.measurable]
  rw [constraintMeasure, if_pos hsurj]
  congr 1
  funext x
  simp [hs, faceForms_section hsurj]
  abel

/-- The constraint measure lives on the common zero set of the forms. -/
theorem constraintMeasure_compl_zero :
    X.constraintMeasure {x | X.faceForms x ≠ 0} = 0 := by
  by_cases h : Function.Surjective X.faceForms
  · rw [constraintMeasure_eq X.faceSection (faceForms_section h), Measure.map_apply]
    · have : (fun x => x - X.faceSection (X.faceForms x)) ⁻¹' {x | X.faceForms x ≠ 0} = ∅ := by
        ext x; simp [faceForms_section h]
      simp [this]
    · exact measurable_id.sub (X.faceSection.continuous_of_finiteDimensional.measurable.comp
        X.faceForms.continuous_of_finiteDimensional.measurable)
    · exact (measurableSet_eq_fun
        X.faceForms.continuous_of_finiteDimensional.measurable measurable_const).compl
  · simp [constraintMeasure, h]

/-- A positive and a negative tetrahedron glued along all four sides, each to the side with the
same index. -/
@[reducible] def doubled : OrderedTriangulation where
  Tet := Fin 2
  sign := ![1, -1]
  partner := fun (t, i) => (t.rev, i)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- When the forms are dependent, as for the double of a tetrahedron, the measure is zero and
the partition function does not converge. -/
theorem doubled_dependent :
    ¬ Function.Surjective doubled.faceForms ∧ doubled.constraintMeasure = 0 ∧
      ∀ (α : doubled.Shape) (b : ℂ), ¬ α.IsConvergent b := by
  have h : ¬ Function.Surjective doubled.faceForms := fun hs => by
    obtain ⟨x, hx⟩ := hs ![1, 0]
    have hf : ∀ i, doubled.face 1 i = doubled.face 0 i := fun i =>
      Quot.sound (by revert i; decide)
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    rw [faceForms_apply] at h0 h1
    simp [hf] at h0 h1
    linarith
  exact ⟨h, if_neg h, fun α b hc => h hc.1⟩

/-! ## Partition functions of the examples -/

/-- The damping factor is positive and at most one. -/
theorem gaussianDamping_le_one (X : OrderedTriangulation) (ε : ℝ) (hε : 0 ≤ ε)
    (x : X.Face → ℝ) : 0 < gaussianDamping ε x ∧ gaussianDamping ε x ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 <| mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε)
    (Finset.sum_nonneg fun f _ => sq_nonneg _)⟩

/-- Without tetrahedra the partition function is evaluation of the test function. -/
theorem partitionFunction_empty (X : OrderedTriangulation) [IsEmpty X.Tet] (α : X.Shape) (b : ℂ)
    (φ : (X.BoundaryFace → ℝ) → ℂ) : α.partitionFunction b φ = φ 0 := by
  have : IsEmpty X.Face := ⟨fun f => Quot.ind (β := fun _ => False) (fun s => isEmptyElim s.1) f⟩
  have hs : Function.Surjective X.faceForms := fun u => ⟨0, Subsingleton.elim _ _⟩
  have hpre : X.faceForms ⁻¹' Set.Icc 0 1 = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨fun t => isEmptyElim t, fun t => isEmptyElim t⟩
  have hm : X.constraintMeasure = volume := by
    rw [constraintMeasure, if_pos hs, hpre, Measure.restrict_univ,
      show (fun x => x - X.faceSection (X.faceForms x)) = id from
        funext fun x => Subsingleton.elim _ _, Measure.map_id]
  have hc : ∀ ε : ℝ, ∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x
      ∂X.constraintMeasure = φ 0 := fun ε => by
    rw [hm, integral_unique]
    simp [Shape.integrand, gaussianDamping, Measure.real, volume_pi]
    exact congrArg φ (funext fun s => isEmptyElim s.1.1)
  simp only [Shape.partitionFunction, hc]
  exact tendsto_const_nhds.limUnder_eq

/-- The faces of a tetrahedron alone are its four sides. -/
def tetrahedronFace (ε : ℤˣ) : (tetrahedron ε).Face ≃ Fin 4 where
  toFun := Quot.lift (fun s => s.2) fun s s' h => congrArg Prod.snd h
  invFun i := (tetrahedron ε).face 0 i
  left_inv := by
    rintro ⟨t, i⟩
    obtain rfl : t = 0 := Subsingleton.elim t 0
    rfl
  right_inv _ := rfl

/-- The partition function of one tetrahedron is the pairing of its weight on
`x₁ = x₀ + x₂` with the test function: the integral over `x₀`, `x₂`, `x₃`, the variable in place
of `x₁` running over an interval of length `1`. -/
theorem partitionFunction_tetrahedron (ε : ℤˣ) (α : (tetrahedron ε).Shape) (b : ℂ)
    (φ : ((tetrahedron ε).BoundaryFace → ℝ) → ℂ)
    (hm : Measurable fun x => α.integrand b x * φ ((tetrahedron ε).boundaryValues x))
    (hi : Integrable (fun x => α.integrand b x * φ ((tetrahedron ε).boundaryValues x))
      (tetrahedron ε).constraintMeasure) :
    α.partitionFunction b φ = ∫ y : Fin 4 → ℝ in {y | y 1 ∈ Set.Icc 0 1},
      tetrahedralFactor b ε (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi)
          ![y 0, y 0 + y 2, y 2, y 3] *
        φ fun s => ![y 0, y 0 + y 2, y 2, y 3] s.1.2 := by
  classical
  let s : ((tetrahedron ε).Tet → ℝ) →ₗ[ℝ] (tetrahedron ε).Face → ℝ := LinearMap.pi fun f =>
    if tetrahedronFace ε f = 1 then -LinearMap.proj (0 : Fin 1) else 0
  have hL : ∀ x (t : (tetrahedron ε).Tet), (tetrahedron ε).faceForms x t =
      x ((tetrahedron ε).face 0 0) - x ((tetrahedron ε).face 0 1) +
        x ((tetrahedron ε).face 0 2) := fun x t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    rfl
  have hs : ∀ u, (tetrahedron ε).faceForms (s u) = u := fun u => funext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    have h : ∀ i, tetrahedronFace ε ((tetrahedron ε).face 0 i) = i := fun _ => rfl
    simp only [hL, s, LinearMap.pi_apply, h]
    simp +decide
  rw [α.partitionFunction_eq_integral hi]
  rw [constraintMeasure_eq s hs]
  rw [integral_map]
  rotate_left
  · exact (measurable_id.sub (s.continuous_of_finiteDimensional.measurable.comp
      (tetrahedron ε).faceForms.continuous_of_finiteDimensional.measurable)).aemeasurable
  · exact hm.aestronglyMeasurable
  let p : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  let T : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ := LinearMap.pi ![p 0, p 0 - p 1 + p 2, p 2, p 3]
  have hdet : LinearMap.det T = -1 := by
    rw [← LinearMap.det_toMatrix', Matrix.det_succ_row_zero]
    simp [T, p, LinearMap.toMatrix', Matrix.det_fin_three, Fin.succAbove,
      Pi.single_apply]
  have hT : MeasurePreserving T volume volume :=
    ⟨T.continuous_of_finiteDimensional.measurable, by
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]; simp⟩
  have hπ := volume_measurePreserving_piCongrLeft (fun _ : (tetrahedron ε).Face => ℝ)
    (tetrahedronFace ε).symm
  have hcomp := hπ.comp hT
  conv_lhs => rw [← hcomp.map_eq]
  rw [Measure.restrict_map hcomp.measurable
    ((tetrahedron ε).faceForms.continuous_of_finiteDimensional.measurable measurableSet_Icc), integral_map]
  rotate_left
  · exact hcomp.measurable.aemeasurable
  · exact (hm.comp (measurable_id.sub (s.continuous_of_finiteDimensional.measurable.comp
      (tetrahedron ε).faceForms.continuous_of_finiteDimensional.measurable))).aestronglyMeasurable
  have hval : ∀ (y : Fin 4 → ℝ) (i : Fin 4),
      (MeasurableEquiv.piCongrLeft (fun _ : (tetrahedron ε).Face => ℝ) (tetrahedronFace ε).symm) (T y)
        ((tetrahedron ε).face 0 i) = T y i := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : (tetrahedron ε).Face => ℝ) _ _ i
  have hset : (fun y => (MeasurableEquiv.piCongrLeft (fun _ : (tetrahedron ε).Face => ℝ)
      (tetrahedronFace ε).symm) (T y)) ⁻¹' ((tetrahedron ε).faceForms ⁻¹' Set.Icc 0 1) =
      {y | y 1 ∈ Set.Icc 0 1} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Set.mem_ofPred_eq, hL, hval]
    simp only [T, p, LinearMap.pi_apply]
    simp
    ring_nf
  rw [show (_ ∘ _) ⁻¹' _ = _ from hset]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hx : ∀ (t : (tetrahedron ε).Tet) (i : Fin 4),
      ((MeasurableEquiv.piCongrLeft (fun _ : (tetrahedron ε).Face => ℝ)
        (tetrahedronFace ε).symm) (T y) - s ((tetrahedron ε).faceForms
        ((MeasurableEquiv.piCongrLeft (fun _ : (tetrahedron ε).Face => ℝ)
          (tetrahedronFace ε).symm) (T y)))) ((tetrahedron ε).face t i) =
        ![y 0, y 0 + y 2, y 2, y 3] i := by
    intro t i
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    simp only [Pi.sub_apply, hval, s, LinearMap.pi_apply]
    rw [show tetrahedronFace ε ((tetrahedron ε).face 0 i) = i from rfl]
    fin_cases i <;> simp [T, p, hL, hval] <;> ring
  have e : (tetrahedron ε).boundaryValues ((MeasurableEquiv.piCongrLeft
      (fun _ : (tetrahedron ε).Face => ℝ) (tetrahedronFace ε).symm) (T y) -
        s ((tetrahedron ε).faceForms ((MeasurableEquiv.piCongrLeft
          (fun _ : (tetrahedron ε).Face => ℝ) (tetrahedronFace ε).symm) (T y)))) =
      fun s => ![y 0, y 0 + y 2, y 2, y 3] s.1.2 := funext fun s => hx _ _
  simp only [Function.comp_apply, Shape.integrand, hx, e]
  exact congrArg (· * _) (Fin.prod_univ_one _)

/-! ## Convergent and divergent examples -/

/-- The factor at `b = 1`, `α₁ = 1/2`, `α₃ = 1/4` is continuous. -/
theorem continuous_tetrahedralFactor_half (ε : ℤˣ) :
    Continuous (tetrahedralFactor 1 ε (1 / 2) (1 / 4)) := by
  have hΦ : ∀ x : Fin 4 → ℝ, ∀ z : ℂ,
      z = ((x 3 - x 2 : ℝ) : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I →
        ContinuousAt (faddeevPhiC 1) z ∧ faddeevPhiC 1 z ≠ 0 := by
    intro x z hz
    have him : |z.im| < (1 + (1 : ℝ)⁻¹) / 2 := by rw [hz]; norm_num
    have he : faddeevPhiC 1 = faddeevPhi 1 := funext fun w => by
      rw [← Complex.ofReal_one, faddeevPhiC_ofReal one_pos]
    rw [he]
    exact ⟨(StateIntegral.differentiableAt_faddeevPhi one_pos him).continuousAt,
      StateIntegral.faddeevPhi_ne_zero one_pos him⟩
  refine continuous_iff_continuousAt.2 fun x => ?_
  have harg : ((x 3 : ℝ) : ℂ) - x 2 + (1 - ((1 / 2 : ℝ) : ℂ)) * (1 + 1⁻¹) / (2 * I) =
      ((x 3 - x 2 : ℝ) : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> norm_num
  have hd : ContinuousAt (fun y : Fin 4 → ℝ => faddeevPhiC 1 (((y 3 : ℝ) : ℂ) - y 2 +
      (1 - ((1 / 2 : ℝ) : ℂ)) * (1 + 1⁻¹) / (2 * I))) x :=
    ContinuousAt.comp (g := faddeevPhiC 1) (hΦ x _ harg).1 (by fun_prop)
  have hnum : ContinuousAt (fun y : Fin 4 → ℝ => exp (2 * Real.pi * I * ((y 3 : ℝ) - y 2) *
      ((y 0 : ℝ) + ((1 / 4 : ℝ) : ℂ) * (1 + 1⁻¹) / (2 * I)) + Real.pi * I *
      ((1 / 2 : ℝ) * (1 / 4 : ℝ) + (((1 / 2 : ℝ) : ℂ) - (1 / 4 : ℝ)) / 3 -
        (2 * ((1 + 1⁻¹) ^ 2 : ℂ)⁻¹ + 1) / 6) / (4 * ((1 + 1⁻¹) ^ 2 : ℂ)⁻¹))) x := by
    fun_prop
  have hw := hnum.div hd (hΦ x _ harg).2
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact hw
  · exact (Complex.continuous_conj.continuousAt.comp hw)

/-- The shape with the angles `π/2`, `π/4`, `π/4` in every tetrahedron. -/
def halfShape (X : OrderedTriangulation) : X.Shape where
  angle _ := ![Real.pi / 2, Real.pi / 4, Real.pi / 4]
  angle_pos _ j := by fin_cases j <;> simp <;> positivity
  sum_angle _ := by rw [Fin.sum_univ_three]; simp; ring

theorem integrand_halfShape (X : OrderedTriangulation) (x : X.Face → ℝ) :
    (halfShape X).integrand 1 x =
      ∏ t, tetrahedralFactor 1 (X.sign t) (1 / 2) (1 / 4) fun i => x (X.face t i) := by
  have h2 : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp
  have h4 : Real.pi / 4 / Real.pi = 1 / 4 := by field_simp
  simp [Shape.integrand, halfShape, h2, h4]

theorem continuous_integrand_halfShape (X : OrderedTriangulation) :
    Continuous ((halfShape X).integrand 1) := by
  rw [funext (integrand_halfShape X)]
  exact continuous_finsetProd _ fun t _ =>
    (continuous_tetrahedralFactor_half _).comp (by fun_prop)

/-- The constraint measure in coordinates: Lebesgue measure of the slab, projected. -/
theorem constraintMeasure_coord {ι : Type*} [Fintype ι] (e : ι ≃ X.Face)
    (s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ) (hs : ∀ u, X.faceForms (s u) = u) :
    X.constraintMeasure = Measure.map
      (fun y => MeasurableEquiv.piCongrLeft (fun _ : X.Face => ℝ) e y -
        s (X.faceForms (MeasurableEquiv.piCongrLeft (fun _ : X.Face => ℝ) e y)))
      (volume.restrict {y : ι → ℝ |
        X.faceForms (MeasurableEquiv.piCongrLeft (fun _ : X.Face => ℝ) e y) ∈ Set.Icc 0 1}) := by
  have hπ := volume_measurePreserving_piCongrLeft (fun _ : X.Face => ℝ) e
  have hL : Measurable X.faceForms := X.faceForms.continuous_of_finiteDimensional.measurable
  rw [constraintMeasure_eq s hs]
  conv_lhs => rw [← hπ.map_eq, Measure.restrict_map hπ.measurable (hL measurableSet_Icc)]
  rw [Measure.map_map (g := fun x => x - s (X.faceForms x))]
  · rfl
  · exact measurable_id.sub (s.continuous_of_finiteDimensional.measurable.comp hL)
  · exact hπ.measurable

/-- The faces of the H-triangulation of the trefoil: `∂₀ = ∂₃` and `∂₁ = ∂₂`. -/
def trefoilHFace : Fin 2 ≃ trefoilH.Face where
  toFun := fun i => trefoilH.face 0 (i.castLE (by norm_num))
  invFun := Quot.lift (fun s => (![0, 1, 1, 0] : Fin 4 → Fin 2) s.2) (by decide)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨t, i⟩
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)

/-- The H-triangulation of the trefoil with the angles `π/2, π/4, π/4` has a convergent partition
function, the integral of the weight over the line `x₀ = 0`. -/
theorem trefoilH_partitionFunction :
    (halfShape trefoilH).IsConvergent 1 ∧
      ∀ φ : (trefoilH.BoundaryFace → ℝ) → ℂ, (halfShape trefoilH).partitionFunction 1 φ =
        ∫ y : Fin 2 → ℝ in {y | y 0 ∈ Set.Icc 0 1},
          tetrahedralFactor 1 1 (1 / 2) (1 / 4) ![0, y 1, y 1, 0] * φ 0 := by
  classical
  let s : (trefoilH.Tet → ℝ) →ₗ[ℝ] trefoilH.Face → ℝ := LinearMap.pi fun f =>
    if trefoilHFace.symm f = 0 then LinearMap.proj (0 : Fin 1) else 0
  have hf : ∀ i, trefoilH.face 0 i = trefoilHFace ((![0, 1, 1, 0] : Fin 4 → Fin 2) i) := by
    intro i; fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  have hL : ∀ x t, trefoilH.faceForms x t = x (trefoilHFace 0) := fun x t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    rw [faceForms_apply, hf, hf, hf]
    simp
  have hs : ∀ u, trefoilH.faceForms (s u) = u := fun u => funext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    simp [hL, s]
  set e := MeasurableEquiv.piCongrLeft (fun _ : trefoilH.Face => ℝ) trefoilHFace with he
  have hval : ∀ y i, e y (trefoilHFace i) = y i := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : trefoilH.Face => ℝ) _ y i
  have hslab : {y : Fin 2 → ℝ | trefoilH.faceForms (e y) ∈ Set.Icc 0 1} =
      {y | y 0 ∈ Set.Icc 0 1} := by
    ext y; simp [hL, hval, Pi.le_def]
  have hP : ∀ (y : Fin 2 → ℝ) i, (e y - s (trefoilH.faceForms (e y))) (trefoilH.face 0 i) =
      ![0, y 1, y 1, 0] i := by
    intro y i
    rw [hf, Pi.sub_apply, hval]
    fin_cases i <;> simp [s, hL, hval]
  have hcont : ∀ φ : (trefoilH.BoundaryFace → ℝ) → ℂ,
      Continuous fun x => (halfShape trefoilH).integrand 1 x * φ (trefoilH.boundaryValues x) := by
    intro φ
    have : IsEmpty trefoilH.BoundaryFace := ⟨fun s => (by decide : ∀ s, trefoilH.partner s ≠ s) _ s.2⟩
    have hc : Continuous φ := continuous_of_const fun a b => congrArg φ (Subsingleton.elim a b)
    exact (continuous_integrand_halfShape _).mul (hc.comp (by unfold boundaryValues; fun_prop))
  have hval' : ∀ (φ : (trefoilH.BoundaryFace → ℝ) → ℂ) (y : Fin 2 → ℝ),
      (halfShape trefoilH).integrand 1 (e y - s (trefoilH.faceForms (e y))) *
        φ (trefoilH.boundaryValues (e y - s (trefoilH.faceForms (e y)))) =
      tetrahedralFactor 1 1 (1 / 2) (1 / 4) ![0, y 1, y 1, 0] * φ 0 := by
    intro φ y
    rw [integrand_halfShape]
    refine congrArg₂ (· * ·) ((Fin.prod_univ_one _).trans ?_) (congrArg φ (funext fun s => ?_))
    · simp only [hP]; rfl
    · exact absurd s.2 ((by decide : ∀ s, trefoilH.partner s ≠ s) _)
  have hPm : Measurable fun y => e y - s (trefoilH.faceForms (e y)) :=
    e.measurable.sub (s.continuous_of_finiteDimensional.measurable.comp
      (trefoilH.faceForms.continuous_of_finiteDimensional.measurable.comp e.measurable))
  suffices hconv : (halfShape trefoilH).IsAbsolutelyConvergent 1 by
    refine ⟨hconv.isConvergent, fun φ => ?_⟩
    rw [(halfShape trefoilH).partitionFunction_eq_integral_of_isClosed
      (by unfold IsClosed; decide) hconv, constraintMeasure_coord trefoilHFace s hs, ← he, hslab,
      integral_map hPm.aemeasurable (hcont φ).aestronglyMeasurable]
    simp only [hval']
  refine ⟨fun u => ⟨s u, hs u⟩, fun φ => ?_, by simp, by simp⟩
  rw [constraintMeasure_coord trefoilHFace s hs, ← he, hslab,
    integrable_map_measure (hcont φ).aestronglyMeasurable hPm.aemeasurable]
  simp only [Function.comp_def, hval']
  have hexp : Integrable fun t : ℝ => Real.exp (-(Real.pi / 2 * |t|)) := by
    simpa [neg_mul] using StateIntegral.integrable_exp_neg_mul_abs (a := Real.pi / 2)
      (by positivity)
  have hI : Integrable ((Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hg : Integrable fun y : Fin 2 → ℝ =>
      ‖φ 0‖ * ∏ i, (![(Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : ℝ),
        fun t => Real.exp (-(Real.pi / 2 * |t|))] : Fin 2 → ℝ → ℝ) i (y i) := by
    refine (Integrable.fintype_prod fun i => ?_).const_mul _
    fin_cases i
    · exact hI
    · exact hexp
  refine hg.integrableOn.mono' ?_ ?_
  · exact (((continuous_tetrahedralFactor_half 1).comp (by fun_prop)).mul
      continuous_const).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem (measurableSet_Icc.preimage (measurable_pi_apply 0))
      fun y hy => ?_
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Set.indicator_of_mem (by exact hy), one_mul]
    refine le_of_sq_le_sq ((norm_tetrahedralFactor_le 1 _).trans (le_of_eq ?_))
      (Real.exp_nonneg _)
    rw [sq, ← Real.exp_add]
    simp
    ring

/-- One tetrahedron alone with the angles `π/2, π/4, π/4` converges at `b = 1`. -/
theorem tetrahedron_isConvergent (ε : ℤˣ) : (halfShape (tetrahedron ε)).IsConvergent 1 := by
  classical
  refine Shape.IsAbsolutelyConvergent.isConvergent ?_
  let X := tetrahedron ε
  let p : Fin 4 → (X.Face → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj (X.face 0 i)
  let s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ := LinearMap.pi fun f =>
    if tetrahedronFace ε f = 1 then -LinearMap.proj (0 : Fin 1) else 0
  have hf : ∀ i, tetrahedronFace ε (X.face 0 i) = i := fun _ => rfl
  have hL : ∀ x t, X.faceForms x t = x (X.face 0 0) - x (X.face 0 1) + x (X.face 0 2) :=
    fun x t => by
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
      rfl
  have hs : ∀ u, X.faceForms (s u) = u := fun u => funext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    simp only [hL, s, LinearMap.pi_apply, hf]
    simp +decide
  letI : Fintype (tetrahedron ε).BoundaryFace := instFintypeBoundaryFace _
  refine ⟨fun u => ⟨s u, hs u⟩, fun φ => ?_, by simp, by simp⟩
  set e := MeasurableEquiv.piCongrLeft (fun _ : X.Face => ℝ) (tetrahedronFace ε).symm with he
  have hval : ∀ y i, e y (X.face 0 i) = y i := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : X.Face => ℝ) _ y i
  set P := fun y : Fin 4 → ℝ => e y - s (X.faceForms (e y)) with hPdef
  have hP : ∀ (y : Fin 4 → ℝ) i, P y (X.face 0 i) = ![y 0, y 0 + y 2, y 2, y 3] i := by
    intro y i
    simp only [hPdef, Pi.sub_apply, hval, s, LinearMap.pi_apply, hf]
    fin_cases i <;> simp [hL, hval]
    ring
  have hc : Continuous fun x => (halfShape X).integrand 1 x * φ (X.boundaryValues x) :=
    (continuous_integrand_halfShape _).mul
      (φ.continuous.comp (by unfold boundaryValues; fun_prop))
  have hPm : Measurable P := e.measurable.sub (s.continuous_of_finiteDimensional.measurable.comp
    (X.faceForms.continuous_of_finiteDimensional.measurable.comp e.measurable))
  rw [constraintMeasure_coord (tetrahedronFace ε).symm s hs, ← he,
    integrable_map_measure hc.aestronglyMeasurable hPm.aemeasurable]
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ z, (1 + ‖z‖) ^ 5 * ‖φ z‖ ≤ C :=
    ⟨_, by positivity, fun z => (le_of_eq (by rw [norm_iteratedFDeriv_zero])).trans
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) le_rfl le_rfl φ z)⟩
  have hint : Integrable fun y : Fin 4 → ℝ => C * 2 ^ 5 * (1 + ‖y‖) ^ (-(5 : ℝ)) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hint.integrableOn.mono'
    (hc.aestronglyMeasurable.comp_measurable hPm) ?_
  refine ae_restrict_of_forall_mem ((X.faceForms.continuous_of_finiteDimensional.measurable.comp
    e.measurable) measurableSet_Icc) fun y hy => ?_
  have hy1 : |y 0 - y 1 + y 2| ≤ 1 := by
    have h := hy.1 (0 : Fin 1)
    have h' := hy.2 (0 : Fin 1)
    simp only [Function.comp_apply, hL, hval, Pi.zero_apply, Pi.one_apply] at h h'
    rw [abs_le]; constructor <;> linarith
  set z := X.boundaryValues (P y) with hz
  have hzv : ∀ i, |![y 0, y 0 + y 2, y 2, y 3] i| ≤ ‖z‖ := fun i => by
    rw [← hP, ← Real.norm_eq_abs]
    exact norm_le_pi_norm z ⟨(0, i), rfl⟩
  have hn : 1 + ‖y‖ ≤ 2 * (1 + ‖z‖) := by
    have h : ‖y‖ ≤ 1 + 2 * ‖z‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have h0 := abs_le.1 (hzv 0)
      have h1 := abs_le.1 (hzv 1)
      have h2 := abs_le.1 (hzv 2)
      have h3 := abs_le.1 (hzv 3)
      have h5 := abs_le.1 hy1
      simp at h0 h1 h2 h3
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i <;> simp <;> constructor <;> linarith
    linarith
  have hw : ‖(halfShape X).integrand 1 (P y)‖ ≤ 1 := by
    rw [integrand_halfShape, Fin.prod_univ_one]
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ((norm_tetrahedralFactor_le _ _).trans ?_)
    rw [Real.exp_le_one_iff, neg_nonpos]
    positivity
  rw [Function.comp_apply, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
  rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  calc (1 + ‖y‖) ^ 5 * ‖φ z‖ ≤ (2 * (1 + ‖z‖)) ^ 5 * ‖φ z‖ := by gcongr
    _ ≤ C * 2 ^ 5 := by
      rw [mul_pow, mul_comm C, mul_assoc]
      gcongr
      exact hC z

/-- The faces of a tetrahedron with its first two sides glued: `∂₀ = ∂₁`, `∂₂` and `∂₃`. -/
def oneGluingFace : Fin 3 ≃ oneGluing.Face where
  toFun := fun i => oneGluing.face 0 i.succ
  invFun := Quot.lift (fun s => (![0, 0, 1, 2] : Fin 4 → Fin 3) s.2) (by decide)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨t, i⟩
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)

/-- One tetrahedron with its first two sides glued does not converge absolutely: the modulus of
the integrand does not depend on the variable of the glued face. -/
theorem oneGluing_not_isAbsolutelyConvergent :
    ¬ (halfShape oneGluing).IsAbsolutelyConvergent 1 := by
  classical
  rintro ⟨-, hint, -⟩
  letI : Fintype oneGluing.BoundaryFace := instFintypeBoundaryFace _
  let bump : ContDiffBump (0 : oneGluing.BoundaryFace → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : HasCompactSupport fun x => ((bump x : ℝ) : ℂ) :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  let φ := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)
  let s : (oneGluing.Tet → ℝ) →ₗ[ℝ] oneGluing.Face → ℝ := LinearMap.pi fun f =>
    if oneGluingFace.symm f = 1 then LinearMap.proj (0 : Fin 1) else 0
  have hf : ∀ i, oneGluing.face 0 i = oneGluingFace ((![0, 0, 1, 2] : Fin 4 → Fin 3) i) := by
    intro i; fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  have hL : ∀ x t, oneGluing.faceForms x t = x (oneGluingFace 1) := fun x t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    rw [faceForms_apply, hf, hf, hf]
    simp
  have hs : ∀ u, oneGluing.faceForms (s u) = u := fun u => funext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    simp [hL, s]
  set e := MeasurableEquiv.piCongrLeft (fun _ : oneGluing.Face => ℝ) oneGluingFace with he
  have hval : ∀ y i, e y (oneGluingFace i) = y i := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : oneGluing.Face => ℝ) _ y i
  set P := fun y : Fin 3 → ℝ => e y - s (oneGluing.faceForms (e y)) with hPdef
  have hP : ∀ (y : Fin 3 → ℝ) i, P y (oneGluing.face 0 i) = ![y 0, y 0, 0, y 2] i := by
    intro y i
    rw [hf, hPdef]
    fin_cases i <;> simp [s, hL, hval]
  have hc : Continuous fun x =>
      (halfShape oneGluing).integrand 1 x * φ (oneGluing.boundaryValues x) :=
    (continuous_integrand_halfShape _).mul
      (φ.continuous.comp (by unfold boundaryValues; fun_prop))
  have hPm : Measurable P := e.measurable.sub (s.continuous_of_finiteDimensional.measurable.comp
    (oneGluing.faceForms.continuous_of_finiteDimensional.measurable.comp e.measurable))
  have h := hint φ
  rw [constraintMeasure_coord oneGluingFace s hs, ← he,
    integrable_map_measure hc.aestronglyMeasurable hPm.aemeasurable] at h
  set B : Set (Fin 3 → ℝ) :=
    Set.univ.pi ![Set.univ, Set.Ioo (0 : ℝ) 1, Set.Ioo (-1 : ℝ) 1] with hBdef
  have hB : volume B = ⊤ := by
    rw [hBdef, volume_pi_pi, Fin.prod_univ_three]
    simp [ENNReal.top_mul]
  obtain ⟨c, hc0, hc1⟩ : ∃ c, 0 < c ∧ ∀ y ∈ B,
      c ≤ ‖(halfShape oneGluing).integrand 1 (P y) * φ (oneGluing.boundaryValues (P y))‖ := by
    obtain ⟨c, hc0, hc1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_forall_le'
      (f := fun u => Real.exp (Real.pi * u) / (1 + Real.exp (2 * Real.pi * u)))
      (by fun_prop (disch := intros; positivity)) (a := 0) fun u _ => by positivity
    refine ⟨Real.sqrt c, Real.sqrt_pos.2 hc0, fun y hy => ?_⟩
    have hy2 : y 2 ∈ Set.Ioo (-1 : ℝ) 1 := by simpa using hy 2 (Set.mem_univ _)
    have hφ : φ (oneGluing.boundaryValues (P y)) = 1 := by
      refine congrArg Complex.ofReal (bump.one_of_mem_closedBall ?_)
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      rintro ⟨⟨t, i⟩, hti⟩
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
      rw [boundaryValues, hP]
      fin_cases i
      · exact absurd hti (by decide)
      · exact absurd hti (by decide)
      · simp
      · simpa [abs_le] using And.intro hy2.1.le hy2.2.le
    rw [hφ, mul_one, integrand_halfShape, Fin.prod_univ_one]
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [sq_norm_tetrahedralFactor_half, hP, hP]
    refine (hc1 (y 2) ⟨hy2.1.le, hy2.2.le⟩).trans (le_of_eq ?_)
    simp only [Matrix.cons_val]
    ring_nf
  have hsub : B ⊆ {y : Fin 3 → ℝ | oneGluing.faceForms (e y) ∈ Set.Icc 0 1} := fun y hy => by
    have hy1 : y 1 ∈ Set.Ioo (0 : ℝ) 1 := by simpa using hy 1 (Set.mem_univ _)
    simp [hL, hval, Pi.le_def, hy1.1.le, hy1.2.le]
  have hfin := Integrable.measure_norm_ge_lt_top h hc0
  refine hfin.ne (eq_top_iff.2 (hB ▸ ?_))
  refine (measure_mono (fun y hy => ?_ : B ⊆ _)).trans (Measure.le_restrict_apply _ _)
  exact ⟨hc1 y hy, hsub hy⟩

/-- One tetrahedron with its first two sides glued has an independent delta factor, and the damped
integrals converge absolutely and have a limit, for every bounded continuous test function. -/
theorem oneGluing_tendsto {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : oneGluing.Shape) {φ : (oneGluing.BoundaryFace → ℝ) → ℂ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ z, ‖φ z‖ ≤ C) :
    Function.Surjective oneGluing.faceForms ∧
      (∀ ε : ℝ, 0 < ε → Integrable (fun x => α.integrand b x * φ (oneGluing.boundaryValues x) *
        gaussianDamping ε x) oneGluing.constraintMeasure) ∧
      Filter.Tendsto (fun ε : ℝ => ∫ x, α.integrand b x * φ (oneGluing.boundaryValues x) *
          gaussianDamping ε x ∂oneGluing.constraintMeasure) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi) 0 *
          φ 0)) := by
  classical
  let s : (oneGluing.Tet → ℝ) →ₗ[ℝ] oneGluing.Face → ℝ := LinearMap.pi fun f =>
    if oneGluingFace.symm f = 1 then LinearMap.proj (0 : Fin 1) else 0
  have hf : ∀ i, oneGluing.face 0 i = oneGluingFace ((![0, 0, 1, 2] : Fin 4 → Fin 3) i) := by
    intro i; fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  have hL : ∀ x t, oneGluing.faceForms x t = x (oneGluingFace 1) := fun x t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    rw [faceForms_apply, hf, hf, hf]
    simp
  have hs : ∀ u, oneGluing.faceForms (s u) = u := fun u => funext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    simp [hL, s]
  set e := MeasurableEquiv.piCongrLeft (fun _ : oneGluing.Face => ℝ) oneGluingFace with he
  have hval : ∀ y i, e y (oneGluingFace i) = y i := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : oneGluing.Face => ℝ) _ y i
  set P := fun y : Fin 3 → ℝ => e y - s (oneGluing.faceForms (e y)) with hPdef
  have hPf : ∀ (y : Fin 3 → ℝ) i, P y (oneGluingFace i) = ![y 0, 0, y 2] i := by
    intro y i
    fin_cases i <;> simp [hPdef, s, hL, hval]
  set W : ℝ → ℂ := fun v =>
    tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi) ![0, 0, 0, v]
  set B : ℝ → oneGluing.BoundaryFace → ℝ := fun v d => ![0, 0, 0, v] d.1.2
  set h : ℝ → ℂ := fun v => W v * φ (B v) with hh
  have hpt : ∀ y : Fin 3 → ℝ, α.integrand b (P y) * φ (oneGluing.boundaryValues (P y)) =
      exp (2 * Real.pi * I * (y 2) * (y 0)) * h (y 2) := by
    intro y
    have hbv : oneGluing.boundaryValues (P y) = B (y 2) := by
      funext ⟨⟨t, i⟩, hti⟩
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
      simp only [boundaryValues, B, hf, hPf]
      fin_cases i
      · exact absurd hti (by decide)
      · exact absurd hti (by decide)
      · simp
      · simp
    rw [hbv, hh, ← mul_assoc]
    refine congrArg (· * _) ?_
    simp only [Shape.integrand, Fin.prod_univ_one, tetrahedralFactor, W, hf, hPf,
      Matrix.cons_val, if_true, mul_div_assoc', ← exp_add]
    congr 2
    push_cast
    ring
  have hdamp : ∀ (ε : ℝ) (y : Fin 3 → ℝ), ((gaussianDamping ε (P y) : ℝ) : ℂ) =
      ((Real.exp (-(ε * y 0 ^ 2)) : ℝ) : ℂ) * ((Real.exp (-(ε * y 2 ^ 2)) : ℝ) : ℂ) := by
    intro ε y
    rw [← ofReal_mul, ← Real.exp_add, gaussianDamping, ← oneGluingFace.sum_comp]
    simp [hPf, Fin.sum_univ_three]
    ring_nf
  have hIc : Continuous (α.integrand b) := α.continuous_integrand hQ hb
  have hslab : {y : Fin 3 → ℝ | oneGluing.faceForms (e y) ∈ Set.Icc 0 1} =
      {y | y 1 ∈ Set.Icc 0 1} := by
    ext y; simp [hL, hval, Pi.le_def]
  have hPm : Measurable P := e.measurable.sub (s.continuous_of_finiteDimensional.measurable.comp
    (oneGluing.faceForms.continuous_of_finiteDimensional.measurable.comp e.measurable))
  have hμ := constraintMeasure_coord oneGluingFace s hs
  rw [← he, hslab] at hμ
  have hc : Continuous h := by
    refine Continuous.mul ?_ (hφ.comp (continuous_pi fun d => ?_))
    · have : W = fun v => α.integrand b (P ![0, 0, v]) := by
        funext v
        simp only [Shape.integrand, Fin.prod_univ_one, W]
        congr 1
        funext i
        rw [hf, hPf]
        fin_cases i <;> simp
      rw [this]
      exact hIc.comp ((continuous_pi fun f => by
        obtain ⟨i, rfl⟩ := oneGluingFace.surjective f
        simp only [hPf]
        fin_cases i <;> simp <;> fun_prop))
    · obtain ⟨⟨t, i⟩, hti⟩ := d
      fin_cases i <;> simp <;> fun_prop
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb
  have hhb : ∀ v, ‖h v‖ ≤ M * C := fun v => by
    have e0 := hpt ![0, 0, v]
    simp only [Matrix.cons_val, ofReal_zero, mul_zero, exp_zero, one_mul] at e0
    rw [← e0, norm_mul]
    exact mul_le_mul (hM _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hM (P ![0, 0, v])))
  have hm : ∀ ε : ℝ, Continuous fun x => α.integrand b x * φ (oneGluing.boundaryValues x) *
      (gaussianDamping ε x : ℂ) := fun ε =>
    (hIc.mul (hφ.comp continuous_boundaryValues)).mul
      (Complex.continuous_ofReal.comp (continuous_gaussianDamping ε))
  have hint : ∀ ε : ℝ, 0 < ε → Integrable (fun x => α.integrand b x *
      φ (oneGluing.boundaryValues x) * gaussianDamping ε x) oneGluing.constraintMeasure := by
    intro ε hε
    rw [hμ, integrable_map_measure (hm ε).aestronglyMeasurable hPm.aemeasurable]
    have hg : Integrable fun y : Fin 3 → ℝ => M * C * ∏ i,
        (![fun t => Real.exp (-ε * t ^ 2), (Set.Icc (0 : ℝ) 1).indicator fun _ => 1,
          fun t => Real.exp (-ε * t ^ 2)] : Fin 3 → ℝ → ℝ) i (y i) := by
      refine (Integrable.fintype_prod fun i => ?_).const_mul _
      fin_cases i
      · exact integrable_exp_neg_mul_sq hε
      · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
      · exact integrable_exp_neg_mul_sq hε
    refine hg.integrableOn.mono' ((hm ε).measurable.comp hPm).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_Icc.preimage (measurable_pi_apply 1))
        fun y hy => ?_)
    have hr : ‖exp (2 * Real.pi * I * (y 2) * (y 0))‖ = 1 := by rw [norm_exp]; simp
    simp only [Function.comp_apply, hpt, hdamp, Fin.prod_univ_three, Matrix.cons_val]
    rw [Set.indicator_of_mem (by exact hy), mul_one, norm_mul, norm_mul (exp _), hr, one_mul,
      ← ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_mul, neg_mul]
    exact mul_le_mul_of_nonneg_right (hhb _) (by positivity)
  have hI : ∀ ε : ℝ, 0 < ε → ∫ x, α.integrand b x * φ (oneGluing.boundaryValues x) *
      gaussianDamping ε x ∂oneGluing.constraintMeasure =
      ∫ v : ℝ, (∫ z : ℝ, exp (2 * Real.pi * I * v * z) * (Real.exp (-(ε * z ^ 2)) : ℝ)) *
        (h v * (Real.exp (-(ε * v ^ 2)) : ℝ)) := by
    intro ε hε
    rw [hμ, integral_map hPm.aemeasurable (hm ε).aestronglyMeasurable]
    simp only [hpt, hdamp]
    set g : ℝ × ℝ → ℂ := fun p => exp (2 * Real.pi * I * p.1 * p.2) *
      (Real.exp (-(ε * p.2 ^ 2)) : ℝ) * (h p.1 * (Real.exp (-(ε * p.1 ^ 2)) : ℝ))
    have hg : Integrable g (volume.prod volume) := by
      refine (((integrable_exp_neg_mul_sq hε).const_mul (M * C)).mul_prod
        (integrable_exp_neg_mul_sq hε)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun p => ?_)
      simp only [g, norm_mul, norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [show (2 * (Real.pi : ℂ) * I * p.1 * p.2).re = 0 by simp, Real.exp_zero, one_mul,
        mul_comm (Real.exp _), neg_mul, neg_mul]
      gcongr
      exact hhb _
    have e3 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
    have e2 := volume_preserving_finTwoArrow ℝ
    calc ∫ y : Fin 3 → ℝ in {y | y 1 ∈ Set.Icc 0 1}, _
        = ∫ p : ℝ × (Fin 2 → ℝ) in Set.Icc (0 : ℝ) 1 ×ˢ Set.univ, g (p.2 1, p.2 0) := by
          rw [← e3.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
          refine setIntegral_congr_set ?_ |>.trans (integral_congr_ae (.of_forall fun y => ?_))
          · exact Filter.EventuallyEq.of_eq (Set.ext fun y => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)
          · simp [g, MeasurableEquiv.piFinSuccAbove, Fin.removeNth, Fin.insertNthEquiv,
              Fin.succAbove]
            ring
      _ = ∫ q : Fin 2 → ℝ, g (q 1, q 0) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
            integral_fun_snd (f := fun q : Fin 2 → ℝ => g (q 1, q 0))]
          simp
      _ = ∫ p : ℝ × ℝ, g p.swap := by
          rw [← e2.integral_comp' fun p : ℝ × ℝ => g p.swap]
          rfl
      _ = ∫ p, g p ∂volume.prod volume := integral_prod_swap g
      _ = _ := by
          rw [integral_prod _ hg]
          simp only [g, integral_mul_const]
  have h0 : h 0 = tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi) 0 *
      φ 0 := by
    have : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by funext i; fin_cases i <;> rfl
    have hB : B 0 = 0 := funext fun d => congrFun this d.1.2
    simp only [hh, W, this, hB]
  refine ⟨fun u => ⟨s u, hs u⟩, hint, ?_⟩
  rw [← h0]
  have heq : (fun ε : ℝ => ∫ v : ℝ, (∫ z : ℝ, exp (2 * Real.pi * I * v * z) *
      (Real.exp (-(ε * z ^ 2)) : ℝ)) * (h v * (Real.exp (-(ε * v ^ 2)) : ℝ))) =ᶠ[nhdsWithin 0
        (Set.Ioi (0 : ℝ))] fun ε => ∫ x, α.integrand b x * φ (oneGluing.boundaryValues x) *
      gaussianDamping ε x ∂oneGluing.constraintMeasure :=
    eventually_nhdsWithin_of_forall fun ε hε => (hI ε hε).symm
  exact (tendsto_integral_fourier_gaussian hc hhb).congr' heq

/-- One tetrahedron with its first two sides glued converges at every shape and every `ℏ > 0`. -/
theorem oneGluing_isConvergent {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : oneGluing.Shape) : α.IsConvergent b := by
  let _ : Fintype oneGluing.BoundaryFace := instFintypeBoundaryFace _
  have h := fun φ : 𝓢(oneGluing.BoundaryFace → ℝ, ℂ) =>
    oneGluing_tendsto hQ hb α φ.continuous (SchwartzMap.norm_le_seminorm ℂ φ)
  exact ⟨(h 0).1, fun φ => ⟨eventually_nhdsWithin_of_forall (h φ).2.1, _, (h φ).2.2⟩,
    (AndersenKashaev.parameter_cases hQ hb).1, by simp [hb]⟩

/-- One tetrahedron with its first two sides glued has the value of p.26 of the paper, a product of
delta functions times a constant: `δ(x₂) δ(x₃)` times `exp (πiφ/(4ℏ)) / Φ_b((1 - α₁) Q / (2i))`. -/
theorem oneGluing_partitionFunction {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : oneGluing.Shape) (φ : 𝓢(oneGluing.BoundaryFace → ℝ, ℂ)) :
    α.partitionFunction b φ =
      tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi) 0 * φ 0 :=
  (oneGluing_tendsto hQ hb α φ.continuous
    (SchwartzMap.norm_le_seminorm ℂ φ)).2.2.limUnder_eq

/-- The two faces of `twoVertexSphere`: `∂₂ = ∂₃` and `∂₀ = ∂₁`. -/
def twoVertexSphereFace : Fin 2 ≃ twoVertexSphere.Face where
  toFun := fun i => twoVertexSphere.face 0 (![2, 0] i)
  invFun := Quot.lift (fun s => (![1, 1, 0, 0] : Fin 4 → Fin 2) s.2) (by decide)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨t, i⟩
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)

/-- The sphere with two vertices has an independent delta factor, but its partition function
diverges: the integrand is constant along the zero set of the form. -/
theorem twoVertexSphere_not_isConvergent (α : twoVertexSphere.Shape) (b : ℂ) :
    Function.Surjective twoVertexSphere.faceForms ∧ ¬ α.IsConvergent b := by
  classical
  set f := twoVertexSphereFace with hfdef
  have hf : ∀ i, twoVertexSphere.face 0 i = f ((![1, 1, 0, 0] : Fin 4 → Fin 2) i) := by
    intro i; fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  have hL : ∀ x t, twoVertexSphere.faceForms x t = x (f 0) := fun x t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    rw [faceForms_apply, hf, hf, hf]
    simp
  let s : (twoVertexSphere.Tet → ℝ) →ₗ[ℝ] twoVertexSphere.Face → ℝ := LinearMap.pi fun d =>
    if f.symm d = 0 then LinearMap.proj (0 : Fin 1) else 0
  have hs : ∀ u, twoVertexSphere.faceForms (s u) = u := fun u => funext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    simp [hL, s]
  refine ⟨fun u => ⟨s u, hs u⟩, ?_⟩
  rintro ⟨-, hlim, hb0, hb1⟩
  have hQb : b + b⁻¹ = (((b + b⁻¹).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hb1)
  have hQ : 0 < (b + b⁻¹).re := by
    rw [Complex.add_re]
    exact add_pos hb0 (AndersenKashaev.inv_re_pos hb0)
  set e := MeasurableEquiv.piCongrLeft (fun _ : twoVertexSphere.Face => ℝ) f with he
  have hval : ∀ y i, e y (f i) = y i := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : twoVertexSphere.Face => ℝ) _ y i
  set P := fun y : Fin 2 → ℝ => e y - s (twoVertexSphere.faceForms (e y)) with hPdef
  have hP : ∀ (y : Fin 2 → ℝ) i, P y (f i) = ![0, y 1] i := by
    intro y i
    fin_cases i <;> simp [hPdef, s, hL, hval]
  have hslab : {y : Fin 2 → ℝ | twoVertexSphere.faceForms (e y) ∈ Set.Icc 0 1} =
      {y | y 0 ∈ Set.Icc 0 1} := by
    ext y; simp [hL, hval, Pi.le_def]
  have hPm : Measurable P := e.measurable.sub (s.continuous_of_finiteDimensional.measurable.comp
    (twoVertexSphere.faceForms.continuous_of_finiteDimensional.measurable.comp e.measurable))
  have hμ := constraintMeasure_coord f s hs
  rw [← he, hslab] at hμ
  -- the integrand is constant on the zero set
  set c := α.integrand b 0 with hc
  have hc0 : c ≠ 0 := α.integrand_ne_zero hQ hQb 0
  have hI : ∀ y, α.integrand b (P y) = c := fun y => by
    simp only [hc, Shape.integrand, Fin.prod_univ_one, tetrahedralFactor, hf, hP]
    simp
  have : IsEmpty twoVertexSphere.BoundaryFace :=
    ⟨fun s => (by decide : ∀ s, twoVertexSphere.partner s ≠ s) _ s.2⟩
  let _ : Fintype twoVertexSphere.BoundaryFace := instFintypeBoundaryFace _
  have hone : HasCompactSupport fun _ : twoVertexSphere.BoundaryFace → ℝ => (1 : ℂ) :=
    (Set.subsingleton_of_subsingleton.finite.isCompact : IsCompact (closure _))
  set φ := hone.toSchwartzMap contDiff_const
  have hφ : ∀ x, φ x = 1 := fun _ => rfl
  obtain ⟨-, z, hz⟩ := hlim φ
  have hval' : ∀ ε : ℝ, 0 < ε → ∫ x, α.integrand b x * φ (twoVertexSphere.boundaryValues x) *
      gaussianDamping ε x ∂twoVertexSphere.constraintMeasure = c * (√(Real.pi / ε) : ℝ) := by
    intro ε hε
    have hcont : Continuous fun x => α.integrand b x * φ (twoVertexSphere.boundaryValues x) *
        (gaussianDamping ε x : ℂ) :=
      ((α.continuous_integrand hQ hQb).mul (φ.continuous.comp continuous_boundaryValues)).mul
        (Complex.continuous_ofReal.comp (continuous_gaussianDamping ε))
    have hg : ∀ y : Fin 2 → ℝ, gaussianDamping ε (P y) = Real.exp (-ε * y 1 ^ 2) := fun y => by
      rw [gaussianDamping, ← f.sum_comp]
      simp [hP, Fin.sum_univ_two]
    rw [hμ, integral_map hPm.aemeasurable hcont.aestronglyMeasurable]
    simp only [hI, hg, hφ]
    rw [show {y : Fin 2 → ℝ | y 0 ∈ Set.Icc 0 1} =
      MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) by ext y; simp,
      show (∫ y in MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ),
          c * 1 * ((Real.exp (-ε * y 1 ^ 2) : ℝ) : ℂ)) = _ from
        (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _)
          (fun p : ℝ × ℝ => c * 1 * ((Real.exp (-ε * p.2 ^ 2) : ℝ) : ℂ)) _,
      Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_fun_snd (f := fun t : ℝ => c * 1 * ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ)),
      integral_const_mul, integral_complex_ofReal, integral_gaussian]
    simp
  have htop : Filter.Tendsto (fun ε : ℝ => ‖c * ((√(Real.pi / ε) : ℝ) : ℂ)‖)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Filter.Tendsto.const_mul_atTop (norm_pos_iff.2 hc0) ?_
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop Real.pi_pos)
  refine not_tendsto_nhds_of_tendsto_atTop (htop.congr' ?_) _ hz.norm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hval' ε hε]

/-- With the angles `π/2, π/4, π/4` every tetrahedron contributes the exponential rate of its
angle `π/4` at the edge `12`. -/
theorem sq_norm_integrand_halfShape (X : OrderedTriangulation) (x : X.Face → ℝ) :
    ‖(halfShape X).integrand 1 x‖ ^ 2 =
      ∏ t, Real.exp (Real.pi * (x (X.face t 3) - x (X.face t 2))) /
        (1 + Real.exp (2 * Real.pi * (x (X.face t 3) - x (X.face t 2)))) := by
  rw [integrand_halfShape, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [sq_norm_tetrahedralFactor_half]
  ring_nf

/-- The normalisation: if the only form is the variable of one of two faces, as for the
H-triangulation of the trefoil, the segment of the zero set where the other variable is at most
`1/2` in absolute value has measure `1`. -/
theorem constraintMeasure_segment (X : OrderedTriangulation) (f : Fin 2 ≃ X.Face) (t₀ : X.Tet)
    (ht : ∀ t, t = t₀) (hL : ∀ x t, X.faceForms x t = x (f 0)) :
    X.constraintMeasure {x | ∀ d, |x d| ≤ 1 / 2} = 1 := by
  classical
  let s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ := LinearMap.pi fun d =>
    if f.symm d = 0 then LinearMap.proj t₀ else 0
  have hs : ∀ u, X.faceForms (s u) = u := fun u => funext fun t => by
    simp [hL, s, ht t]
  set e := MeasurableEquiv.piCongrLeft (fun _ : X.Face => ℝ) f with he
  have hval : ∀ y i, e y (f i) = y i := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : X.Face => ℝ) _ y i
  have hm : MeasurableSet {x : X.Face → ℝ | ∀ d, |x d| ≤ 1 / 2} :=
    MeasurableSet.congr (MeasurableSet.iInter fun d =>
      measurableSet_le (f := fun x : X.Face → ℝ => |x d|) (by fun_prop) measurable_const)
      (Set.ofPred_forall _).symm
  have hPm : Measurable fun y => e y - s (X.faceForms (e y)) :=
    e.measurable.sub (s.continuous_of_finiteDimensional.measurable.comp
      (X.faceForms.continuous_of_finiteDimensional.measurable.comp e.measurable))
  rw [constraintMeasure_coord f s hs, ← he, Measure.map_apply hPm hm,
    Measure.restrict_apply (hPm hm)]
  have hset : (fun y => e y - s (X.faceForms (e y))) ⁻¹' {x | ∀ d, |x d| ≤ 1 / 2} ∩
      {y : Fin 2 → ℝ | X.faceForms (e y) ∈ Set.Icc 0 1} =
      Set.univ.pi ![Set.Icc (0 : ℝ) 1, Set.Icc (-(1 / 2) : ℝ) (1 / 2)] := by
    ext y
    have hne : Nonempty X.Tet := ⟨t₀⟩
    simp [f.surjective.forall, Fin.forall_fin_two, hL, hval, s, Pi.le_def, abs_le]
    tauto
  rw [hset, volume_pi_pi, Fin.prod_univ_two]
  norm_num

/-- If two tetrahedra are glued along all four pairs of sides of equal index, their forms agree
and the partition function does not converge. -/
theorem not_isConvergent_of_double (X : OrderedTriangulation) (α : X.Shape) (b : ℂ) (t u : X.Tet)
    (htu : t ≠ u) (h : ∀ i, X.partner (t, i) = (u, i)) : ¬ α.IsConvergent b := by
  classical
  rintro ⟨hs, -⟩
  obtain ⟨x, hx⟩ := hs (Pi.single t 1)
  have hf : ∀ i, X.face t i = X.face u i := fun i => Quot.sound (h i)
  have h1 := congrFun hx t
  have h2 := congrFun hx u
  rw [faceForms_apply] at h1 h2
  simp [hf, htu.symm] at h1 h2
  linarith

/-- Outside the parameters of the Teichmüller TQFT nothing converges: neither at a `b` without
positive real part, `0` and `-1` among them, nor at `b = 1 + i`, where `ℏ` is not real. -/
theorem not_isConvergent_regime (X : OrderedTriangulation) (α : X.Shape) :
    (∀ b : ℂ, b.re ≤ 0 → ¬ α.IsConvergent b) ∧ ¬ α.IsConvergent (1 + I) :=
  ⟨fun _ hb h => hb.not_gt h.2.2.1, fun h => by
    have := h.2.2.2
    simp [inv_im, normSq] at this
    norm_num at this⟩

/-- The constraint measure splits Lebesgue measure: its translates along any right inverse of
the independent forms, integrated over the values of the forms, make up Lebesgue measure. -/
theorem constraintMeasure_disintegration (s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ)
    (hs : ∀ u, X.faceForms (s u) = u) :
    MeasurePreserving (fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + s p.2)
      (X.constraintMeasure.prod volume) volume := by
  have hX : Function.Surjective X.faceForms := fun u => ⟨s u, hs u⟩
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hX
  rw [hμ.eq_constraintMeasure hX]
  exact hμ.measurePreserving s (LinearMap.ext hs)

/-- Where the sides `∂₁`, `∂₂` of a tetrahedron are glued, as in the H-triangulation of the
trefoil, its delta factor is `δ(x₀)`, as on p.25. -/
theorem trefoilH_support (X : OrderedTriangulation) (t : X.Tet)
    (h₁ : X.partner (t, 1) = (t, 2)) (x : X.Face → ℝ) :
    X.faceForms x t = x (X.face t 0) := by
  rw [faceForms_apply, show X.face t 1 = X.face t 2 from Quot.sound h₁]
  ring

/-- The partition function of one tetrahedron alone is its weight. -/
theorem partitionFunction_tetrahedron_weight (ε : ℤˣ) (α : (tetrahedron ε).Shape) (b : ℂ)
    (φ : ((tetrahedron ε).BoundaryFace → ℝ) → ℂ)
    (hm : Measurable fun x => α.integrand b x * φ ((tetrahedron ε).boundaryValues x))
    (hi : Integrable (fun x => α.integrand b x * φ ((tetrahedron ε).boundaryValues x))
      (tetrahedron ε).constraintMeasure) :
    α.partitionFunction b φ =
      tetrahedralWeight b ε (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi)
        fun z => φ fun s => z s.1.2 := by
  rw [partitionFunction_tetrahedron ε α b φ hm hi, tetrahedralWeight_eq_integral]
  set g : (Fin 3 → ℝ) → ℂ := fun y => tetrahedralFactor b ε (α.angle 0 0 / Real.pi)
    (α.angle 0 2 / Real.pi) ![y 0, y 0 + y 1, y 1, y 2] *
      φ fun s => ![y 0, y 0 + y 1, y 1, y 2] s.1.2
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1
  calc ∫ y : Fin 4 → ℝ in {y | y 1 ∈ Set.Icc 0 1}, _
      = ∫ p : ℝ × (Fin 3 → ℝ) in Set.Icc (0 : ℝ) 1 ×ˢ Set.univ, g p.2 := by
        rw [← he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
        refine setIntegral_congr_set ?_ |>.trans (integral_congr_ae (.of_forall fun y => ?_))
        · exact Filter.EventuallyEq.of_eq (Set.ext fun y => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)
        · simp [g, MeasurableEquiv.piFinSuccAbove, Fin.removeNth, Fin.insertNthEquiv,
            Fin.succAbove]
    _ = _ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          integral_fun_snd]
        simp [g]

/-- A closed formula: the H-triangulation of the trefoil in the three-sphere has, for every shape
`2πa, 2πb', 2πc`, the partition function `exp (-iπ/6) ν_{b',a} / Φ_b(2 c_b c - c_b)` of p.25, where
`c_b = ih` and `ν_{x,y} = exp (4πi c_b² x(x + y)) exp (-πi c_b² (4(x - y) + 1)/6)`. -/
theorem trefoilH_closed_formula {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (α : trefoilH.Shape) :
    let a : ℝ := α.angle 0 0 / (2 * Real.pi)
    let b' : ℝ := α.angle 0 1 / (2 * Real.pi)
    let c : ℝ := α.angle 0 2 / (2 * Real.pi)
    let cb : ℂ := I * StateIntegral.phiHalfWidth b
    α.IsConvergent b ∧ ∀ φ : (trefoilH.BoundaryFace → ℝ) → ℂ, α.partitionFunction b φ =
      exp (-(Real.pi * I / 6)) *
        (exp (4 * Real.pi * I * cb ^ 2 * b' * (b' + a)) *
          exp (-(Real.pi * I * cb ^ 2 * (4 * (b' - a) + 1) / 6))) /
        faddeevPhiC b (2 * cb * c - cb) * φ 0 := by
  intro a b' c cb
  set h : ℝ := StateIntegral.phiHalfWidth b with hh
  have hh0 : 0 < h := StateIntegral.phiHalfWidth_pos hb
  set a₁ := α.angle 0 0 / Real.pi with ha₁
  set a₃ := α.angle 0 2 / Real.pi with ha₃
  have h1 : 0 < a₁ := div_pos (α.angle_pos _ _) Real.pi_pos
  have h3 : 0 < a₃ := div_pos (α.angle_pos _ _) Real.pi_pos
  have h2 : α.angle 0 1 / Real.pi = 1 - a₁ - a₃ := by
    have h' := α.sum_angle 0
    rw [Fin.sum_univ_three] at h'
    rw [ha₁, ha₃]
    field_simp
    linarith
  have h13 : a₁ + a₃ < 1 := by linarith [div_pos (α.angle_pos 0 1) Real.pi_pos]
  set e : ℂ := -(((1 - a₁) * h : ℝ) : ℂ) * I with he
  set M : ℂ := ((a₃ * h : ℝ) : ℂ) * I with hM
  have hei : e.im = -((1 - a₁) * h) := by simp [he]
  have hMi : M.im = a₃ * h := by simp [hM]
  have hea : |e.im| < h := by
    rw [hei, abs_neg, abs_of_pos (mul_pos (by linarith) hh0)]
    exact mul_lt_of_lt_one_left hh0 (by linarith)
  have hM0 : 0 < M.im := by rw [hMi]; positivity
  have hMe : M.im < -e.im := by rw [hMi, hei, neg_neg]; exact mul_lt_mul_of_pos_right (by linarith) hh0
  set K : ℂ := exp (Real.pi * I * ((h : ℂ) ^ 2 * (a₁ * a₃ + (a₁ - a₃) / 3 - 1 / 6) - 1 / 12))
    with hK
  set f : ℝ → ℂ := fun t => exp (-(2 * Real.pi * I * M * t)) / Complex.faddeevPhi b (t + e)
  have hf : Integrable f := StateIntegral.integrable_exp_div_faddeevPhi hb hea hM0 hMe
  -- the forms of the two faces
  classical
  let s : (trefoilH.Tet → ℝ) →ₗ[ℝ] trefoilH.Face → ℝ := LinearMap.pi fun d =>
    if trefoilHFace.symm d = 0 then LinearMap.proj (0 : Fin 1) else 0
  have hF : ∀ i, trefoilH.face 0 i = trefoilHFace ((![0, 1, 1, 0] : Fin 4 → Fin 2) i) := by
    intro i; fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  have hL : ∀ x t, trefoilH.faceForms x t = x (trefoilHFace 0) := fun x t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    rw [faceForms_apply, hF, hF, hF]
    simp
  have hs : ∀ u, trefoilH.faceForms (s u) = u := fun u => funext fun t => by
    obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
    simp [hL, s]
  set E := MeasurableEquiv.piCongrLeft (fun _ : trefoilH.Face => ℝ) trefoilHFace with hE
  have hval : ∀ y i, E y (trefoilHFace i) = y i := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : trefoilH.Face => ℝ) _ y i
  have hslab : {y : Fin 2 → ℝ | trefoilH.faceForms (E y) ∈ Set.Icc 0 1} =
      {y | y 0 ∈ Set.Icc 0 1} := by
    ext y; simp [hL, hval, Pi.le_def]
  set P := fun y : Fin 2 → ℝ => E y - s (trefoilH.faceForms (E y)) with hPdef
  have hP : ∀ (y : Fin 2 → ℝ) i, P y (trefoilH.face 0 i) = ![0, y 1, y 1, 0] i := by
    intro y i
    rw [hF, hPdef]
    simp only [Pi.sub_apply, hval]
    fin_cases i <;> simp [s, hL, hval]
  have hB : IsEmpty trefoilH.BoundaryFace :=
    ⟨fun s => (by decide : ∀ s, trefoilH.partner s ≠ s) _ s.2⟩
  have hQ : (b : ℂ) + (b : ℂ)⁻¹ = 2 * (h : ℂ) := by
    rw [hh, StateIntegral.phiHalfWidth]; push_cast; ring
  have hw : ∀ (φ : (trefoilH.BoundaryFace → ℝ) → ℂ) (y : Fin 2 → ℝ),
      α.integrand b (P y) * φ (trefoilH.boundaryValues (P y)) = K * f (-y 1) * φ 0 := by
    intro φ y
    rw [show trefoilH.boundaryValues (P y) = 0 from funext fun s => isEmptyElim s]
    refine congrArg (· * _) ((Fin.prod_univ_one _).trans ?_)
    have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh0.ne'
    simp only [tetrahedralFactor, if_true, hQ, hP, Matrix.cons_val, f, hK, ← ha₁, ← ha₃,
      faddeevPhiC_ofReal hb, mul_div_assoc', ← exp_add]
    congr 2
    · simp only [hM]
      push_cast
      field_simp
      ring_nf
      simp [I_sq]
    · simp only [he]
      push_cast
      field_simp
      ring_nf
      simp [I_sq]
      ring
  have hI : Integrable (fun y : Fin 2 → ℝ => K * f (-y 1))
      (volume.restrict {y | y 0 ∈ Set.Icc 0 1}) := by
    have hp := (volume_preserving_finTwoArrow ℝ).restrict_preimage
      (measurableSet_Icc.prod MeasurableSet.univ : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hp
    rw [show {y : Fin 2 → ℝ | y 0 ∈ Set.Icc 0 1} =
      MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) by ext y; simp]
    exact (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      ((hf.comp_neg.const_mul K).comp_snd _)
  have hc : ∀ φ : (trefoilH.BoundaryFace → ℝ) → ℂ, AEStronglyMeasurable
      (fun x => α.integrand b x * φ (trefoilH.boundaryValues x)) trefoilH.constraintMeasure := by
    intro φ
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · refine Finset.measurable_prod _ fun t _ => ?_
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
      simp only [tetrahedralFactor, faddeevPhiC_ofReal hb, hQ]
      refine (Measurable.div ?_ ?_)
      · fun_prop
      · refine (Continuous.measurable ?_)
        refine continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
          (StateIntegral.differentiableAt_faddeevPhi' hb ?_).continuousAt (by fun_prop)
        rw [show (((x (trefoilH.face 0 3) : ℝ) : ℂ) - (x (trefoilH.face 0 2) : ℝ) +
          (1 - (a₁ : ℂ)) * (2 * h) / (2 * I)).im = e.im by simp [he, div_im]; ring]
        exact hea
    · exact (Measurable.of_discrete (f := φ)).comp (by unfold boundaryValues; fun_prop)
  have hPm : Measurable P := E.measurable.sub (s.continuous_of_finiteDimensional.measurable.comp
    (trefoilH.faceForms.continuous_of_finiteDimensional.measurable.comp E.measurable))
  have hm := constraintMeasure_coord trefoilHFace s hs
  rw [← hE, hslab] at hm
  have hconv : α.IsAbsolutelyConvergent b := by
    refine ⟨fun u => ⟨s u, hs u⟩, fun φ => ?_, by simpa using hb, by simp⟩
    rw [hm, integrable_map_measure (hm ▸ hc _) hPm.aemeasurable]
    simp only [Function.comp_def, hw]
    exact hI.mul_const _
  refine ⟨hconv.isConvergent, fun φ => ?_⟩
  · rw [α.partitionFunction_eq_integral_of_isClosed (by unfold IsClosed; decide) hconv, hm, integral_map hPm.aemeasurable (hm ▸ hc _)]
    simp only [hw]
    rw [integral_mul_const, show {y : Fin 2 → ℝ | y 0 ∈ Set.Icc 0 1} =
      MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) by ext y; simp,
      show (∫ y in MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ),
          K * f (-y 1)) = _ from (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) (fun p : ℝ × ℝ => K * f (-p.2)) _,
      Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_fun_snd (f := fun t : ℝ => K * f (-t)), integral_const_mul, integral_neg_eq_self f,
      StateIntegral.integral_exp_div_faddeevPhi hb hb1 hea hM0 hMe,
      StateIntegral.betaKappa_eq hb hb1]
    simp
    -- the reflection of the dilogarithm
    set z : ℂ := 2 * cb * c - cb with hz
    have hzi : z = -(-M + h * I) := by
      simp only [hz, cb, c, hM, ha₃, ← hh]; push_cast; ring
    have hr := StateIntegral.faddeevPhi_mul_neg' hb (z := -M + h * I) (by
      rw [show (-M + (h : ℂ) * I).im = (1 - a₃) * h by simp [hMi]; ring,
        abs_of_pos (mul_pos (by linarith) hh0)]
      exact mul_lt_of_lt_one_left hh0 (by linarith))
    rw [← hzi, StateIntegral.faddeevPhi_zero hb] at hr
    have hn : Complex.faddeevPhi b z ≠ 0 := StateIntegral.faddeevPhi_ne_zero' hb (by
      rw [hzi, neg_im, abs_neg, show (-M + (h : ℂ) * I).im = (1 - a₃) * h by simp [hMi]; ring,
        abs_of_pos (mul_pos (by linarith) hh0)]
      exact mul_lt_of_lt_one_left hh0 (by linarith))
    rw [faddeevPhiC_ofReal hb, eq_div_iff hn, eq_div_of_mul_eq hn hr,
      show (a : ℂ) = a₁ / 2 by simp only [a, ha₁]; push_cast; ring,
      show (b' : ℂ) = (1 - a₁ - a₃) / 2 by
        rw [show b' = (1 - a₁ - a₃) / 2 by rw [← h2]; simp only [b']; ring]; push_cast; rfl]
    field_simp
    refine Or.inl ?_
    simp only [hK, ← exp_conj, ← exp_add, sq, hM, he, cb, hh, StateIntegral.phiHalfWidth]
    congr 1
    push_cast
    simp only [map_neg, map_mul, map_div₀, map_add, map_one, map_ofNat, map_pow,
      conj_I, conj_ofReal]
    field_simp
    ring_nf
    simp only [I_sq]
    linear_combination -27648 * ((b : ℂ) * (b : ℂ)⁻¹ + 1) *
      mul_inv_cancel₀ (ofReal_ne_zero.2 hb.ne')

/-! ## Admissibility and convergence -/

/-- The four faces of the triangulation of the complement of the figure-eight knot, named as the
sides of its positive tetrahedron. -/
def figureEightFace : Fin 2 ⊕ Fin 2 ≃ figureEight.Face where
  toFun i := figureEight.face 0 (Sum.elim ![0, 2] ![1, 3] i)
  invFun := Quot.lift (fun s => (![![.inl 0, .inr 0, .inl 1, .inr 1],
    ![.inl 1, .inr 1, .inl 0, .inr 0]] : Fin 2 → Fin 4 → Fin 2 ⊕ Fin 2) s.1 s.2) (by decide)
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by
    rintro ⟨t, i⟩
    fin_cases t <;> fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)

/-- The complement of the figure-eight knot converges absolutely at every shape and every
`ℏ > 0`. -/
theorem figureEight_isAbsolutelyConvergent {b : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (α : figureEight.Shape) : α.IsAbsolutelyConvergent b := by
  classical
  have hf₀ : ∀ i, figureEight.face 0 i = figureEightFace
      ((![.inl 0, .inr 0, .inl 1, .inr 1] : Fin 4 → Fin 2 ⊕ Fin 2) i) := fun i => by
    fin_cases i <;> rfl
  have hf₁ : ∀ i, figureEight.face 1 i = figureEightFace
      ((![.inl 1, .inr 1, .inl 0, .inr 0] : Fin 4 → Fin 2 ⊕ Fin 2) i) := fun i => by
    fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  refine α.isAbsolutelyConvergent_of_forall_shearVar hQ hb (fun u => ?_) fun x hx hu => ?_
  · refine ⟨fun f => Sum.elim (fun _ => 0) (fun j : Fin 2 => -u j) (figureEightFace.symm f),
      funext fun t => (faceForms_apply _ t).trans ?_⟩
    fin_cases t <;> simp [hf₀, hf₁]
  · have h0 := congrFun hx (0 : Fin 2)
    have h1 := congrFun hx (1 : Fin 2)
    have g0 := hu (0 : Fin 2)
    have g1 := hu (1 : Fin 2)
    rw [faceForms_apply] at h0 h1
    simp [shearVar, hf₀, hf₁] at h0 h1 g0 g1
    funext f
    obtain ⟨i | i, rfl⟩ := figureEightFace.surjective f <;> fin_cases i <;>
      simp <;> linarith

/-- The complement of the figure-eight knot converges at every shape and every `ℏ > 0`. -/
theorem figureEight_isConvergent {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : figureEight.Shape) : α.IsConvergent b :=
  (figureEight_isAbsolutelyConvergent hQ hb α).isConvergent

/-- The partition function of the complement of the figure-eight knot is the product of §11 of
the paper: a line integral of the weight of the positive tetrahedron times the complex conjugate
of that of the negative one. -/
theorem figureEight_value {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : figureEight.Shape) :
    α.partitionFunction b 1 =
      (∫ u : ℝ, tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi)
          ![u, u, 0, u]) *
        conj (∫ u : ℝ, tetrahedralFactor b 1 (α.angle 1 0 / Real.pi) (α.angle 1 2 / Real.pi)
          ![u, u, 0, u]) :=
  partitionFunction_figureEight (e := figureEightFace) (Equiv.refl (Fin 2)) rfl rfl
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)) α b
    (α.integrable_integrand_of_isClosed (by unfold IsClosed; decide)
      (figureEight_isAbsolutelyConvergent hQ hb α))

/-- The complement of the trefoil converges absolutely at every shape and every `ℏ > 0`. -/
theorem trefoil_isAbsolutelyConvergent {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : trefoil.Shape) : α.IsAbsolutelyConvergent b := by
  classical
  have hf : ∀ i : Fin 4, trefoil.face 1 i = trefoil.face 0 i.rev := fun i => by
    fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  let g : trefoil.Face → Fin 4 := Quot.lift (fun s => if s.1 = 0 then s.2 else s.2.rev) (by decide)
  have hg : ∀ i, g (trefoil.face 0 i) = i := fun i => rfl
  refine α.isAbsolutelyConvergent_of_forall_shearVar hQ hb (fun u => ?_) fun x hx hu => ?_
  · refine ⟨fun f => ![u 0, 0, 0, u 1] (g f), funext fun t => (faceForms_apply _ t).trans ?_⟩
    fin_cases t <;> simp [hf, hg]
  · have h0 := congrFun hx (0 : Fin 2)
    have h1 := congrFun hx (1 : Fin 2)
    have g0 := hu (0 : Fin 2)
    have g1 := hu (1 : Fin 2)
    rw [faceForms_apply] at h0 h1
    simp [shearVar, hf] at h0 h1 g0 g1
    funext f
    induction f using Quot.ind with
    | mk s =>
      obtain ⟨t, i⟩ := s
      show x (trefoil.face t i) = 0
      fin_cases t <;> fin_cases i <;> simp [hf] <;> linarith

/-- The complement of the trefoil converges at every shape and every `ℏ > 0`. -/
theorem trefoil_isConvergent {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : trefoil.Shape) : α.IsConvergent b :=
  (trefoil_isAbsolutelyConvergent hQ hb α).isConvergent

/-- The H-triangulation of the trefoil converges absolutely at every shape and every `ℏ > 0`. -/
theorem trefoilH_isAbsolutelyConvergent {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : trefoilH.Shape) : α.IsAbsolutelyConvergent b := by
  classical
  have hf : ∀ i, trefoilH.face 0 i = trefoilHFace ((![0, 1, 1, 0] : Fin 4 → Fin 2) i) := by
    intro i; fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  refine α.isAbsolutelyConvergent_of_forall_shearVar hQ hb (fun u => ?_) fun x hx hu => ?_
  · refine ⟨fun f => ![u 0, 0] (trefoilHFace.symm f),
      funext fun t => (faceForms_apply _ t).trans ?_⟩
    fin_cases t
    simp [hf]
  · have h0 := congrFun hx (0 : Fin 1)
    have g0 := hu (0 : Fin 1)
    rw [faceForms_apply] at h0
    simp [shearVar, hf] at h0 g0
    funext f
    obtain ⟨i, rfl⟩ := trefoilHFace.surjective f
    fin_cases i <;> simp <;> linarith

/-- The four faces of the triangulation of the complement of the trefoil, named as the sides of its
first tetrahedron. -/
def trefoilFace : Fin 2 ⊕ Fin 2 ≃ trefoil.Face where
  toFun i := trefoil.face 0 (Sum.elim ![1, 2] ![0, 3] i)
  invFun := Quot.lift (fun s => (![![.inr 0, .inl 0, .inl 1, .inr 1],
    ![.inr 1, .inl 1, .inl 0, .inr 0]] : Fin 2 → Fin 4 → Fin 2 ⊕ Fin 2) s.1 s.2) (by decide)
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by
    rintro ⟨t, i⟩
    fin_cases t <;> fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)

/-- The value of the complement of the trefoil on p.25 of the paper: as the total angle `2πw` of one
edge, and with it that of the other, tends to `2π`, the partition function tends to
`exp (-πi/6) / √3`, whatever `ℏ` is. -/
theorem trefoil_balanced_limit {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) :
    let balanced := Filter.comap (fun α : trefoil.Shape => α.weight (trefoil.edge 0 e03))
      (nhds (2 * Real.pi))
    balanced.NeBot ∧ Filter.Tendsto (fun α : trefoil.Shape => α.partitionFunction b 1) balanced
      (nhds (exp (-(Real.pi * I / 6)) / √3)) := by
  have hw : ∀ α : trefoil.Shape, α.weight (trefoil.edge 0 e03) = α.angle 0 2 + α.angle 1 2 :=
    fun α => (trefoil_weights α).2.1
  have he₀ : ∀ i, trefoil.face 0 i = trefoilFace
      ((![.inr 0, .inl 0, .inl 1, .inr 1] : Fin 4 → Fin 2 ⊕ Fin 2) i) := fun i => by
    fin_cases i <;> rfl
  have he₁ : ∀ i, trefoil.face 1 i = trefoilFace
      ((![.inr 1, .inl 1, .inl 0, .inr 0] : Fin 4 → Fin 2 ⊕ Fin 2) i) := fun i => by
    fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  have hlim := FurtherNotions.TrefoilComplement.tendsto_partitionFunction (X := trefoil) (b := b)
    (τ := Equiv.refl (Fin 2)) (fun t => by fin_cases t <;> rfl) he₀ he₁
    ⟨(AndersenKashaev.parameter_cases hQ hb).1, by simp [hb]⟩ fun α =>
      α.integrable_integrand_of_isClosed (trefoil_weights α).1 (trefoil_isAbsolutelyConvergent hQ hb α)
  simp only [hw]
  refine ⟨Filter.comap_neBot_iff.2 fun t ht => ?_, hlim⟩
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  set s := min (r / 8) (Real.pi / 4)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsπ : s ≤ Real.pi / 4 := min_le_right _ _
  refine ⟨⟨fun _ => ![s, s, Real.pi - 2 * s], fun _ j => ?_, fun _ => ?_⟩, hrt ?_⟩
  · fin_cases j <;> simp <;> linarith [Real.pi_pos]
  · rw [Fin.sum_univ_three]; simp; ring
  · have hsr : s ≤ r / 8 := min_le_left _ _
    simp [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- The partition function depends on `ℏ = (b + b⁻¹) ^ (-2)` alone: two parameters with the same
positive `ℏ` are equal or inverse to each other. -/
theorem partitionFunction_eq_of_hbar_eq {b b' : ℂ} {Q Q' : ℝ} (hQ : 0 < Q) (hQ' : 0 < Q')
    (hb : b + b⁻¹ = (Q : ℂ)) (hb' : b' + b'⁻¹ = (Q' : ℂ)) (h : (Q ^ 2)⁻¹ = (Q' ^ 2)⁻¹)
    (α : X.Shape) (φ : (X.BoundaryFace → ℝ) → ℂ) :
    α.partitionFunction b φ = α.partitionFunction b' φ := by
  have hQQ : Q = Q' := (sq_eq_sq₀ hQ.le hQ'.le).1 (inv_injective h)
  subst hQQ
  have hre := (AndersenKashaev.parameter_cases hQ hb).1
  have h0 : b ≠ 0 := fun h => by simp [h] at hre
  have h0' : b' ≠ 0 := fun h => hQ.ne (by simp [h] at hb'; exact_mod_cast hb')
  have hroot : (b' - b) * (b' - b⁻¹) = 0 := by
    linear_combination b' * (hb' - hb) + mul_inv_cancel₀ h0 - mul_inv_cancel₀ h0'
  rcases mul_eq_zero.1 hroot with e | e
  · rw [sub_eq_zero.1 e]
  · rw [sub_eq_zero.1 e]
    have : ∀ ε α₁ α₃ x, tetrahedralFactor b⁻¹ ε α₁ α₃ x = tetrahedralFactor b ε α₁ α₃ x :=
      fun ε α₁ α₃ x => by
        simp only [tetrahedralFactor, inv_inv, add_comm b⁻¹ b, faddeevPhiC_inv_parameter hre.ne']
    simp only [Shape.partitionFunction, Shape.integrand, this]

/-- A real 2-cycle of the complement of the vertices: a weight on the internal edges whose
signed sum over the three edges of each glued side is zero. -/
def IsEdgeCycle (X : OrderedTriangulation) (g : X.Edge → ℝ) : Prop :=
  (∀ e, ¬ X.IsInternalEdge e → g e = 0) ∧
    ∀ t i, X.partner (t, i) ≠ (t, i) → ∀ p q r : TetEdge,
      p.1 = {i.succAbove 1, i.succAbove 2} → q.1 = {i.succAbove 0, i.succAbove 2} →
      r.1 = {i.succAbove 0, i.succAbove 1} →
      g (X.edge t p) - g (X.edge t q) + g (X.edge t r) = 0

/-- Admissibility in the sense of p.9 gives the independence of the delta factors, the argument of
the proof of convergence in §10: a relation between the forms is a non-zero 2-cycle. -/
theorem exists_isEdgeCycle_of_not_surjective (h : ¬ Function.Surjective X.faceForms) :
    ∃ g, X.IsEdgeCycle g ∧ g ≠ 0 := by
  classical
  obtain ⟨L, hL0, hL⟩ := Submodule.exists_le_ker_of_lt_top _
    (lt_top_iff_ne_top.2 fun h' => h (LinearMap.range_eq_top.1 h'))
  set n : X.Tet → ℝ := fun t => L (Pi.single t 1) with hn
  have hsum : ∀ x, ∑ t, X.faceForms x t * n t = 0 := fun x => by
    have := hL (LinearMap.mem_range_self X.faceForms x)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [hn, Pi.single_apply, eq_comm, show ∀ t : X.Tet,
      (Pi.single t 1 : X.Tet → ℝ) = fun j => if t = j then 1 else 0 from
        fun t => funext fun j => by simp [Pi.single_apply, eq_comm]] using this
  set c : X.Tet × Fin 4 → ℝ := fun s => ![1, -1, 1, 0] s.2 * n s.1 with hc
  -- the weights of the sides of one face cancel
  have hface : ∀ s, (if X.partner s = s then c s else c s + c (X.partner s)) = 0 := fun s₀ => by
    have key := hsum fun f => if f = X.face s₀.1 s₀.2 then 1 else 0
    have hs : ∀ s : X.Tet × Fin 4, X.face s.1 s.2 = X.face s₀.1 s₀.2 ↔
        s ∈ ({s₀, X.partner s₀} : Finset (X.Tet × Fin 4)) := fun s => by
      rw [eq_comm, face_eq_iff]
      simp
    have e : ∑ t, X.faceForms (fun f => if f = X.face s₀.1 s₀.2 then 1 else 0) t * n t =
        ∑ s : X.Tet × Fin 4, if s ∈ ({s₀, X.partner s₀} : Finset _) then c s else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [← hs, Fin.sum_univ_four, faceForms_apply, hc]
      split_ifs <;> simp <;> ring
    rw [key, Finset.sum_ite_mem, Finset.univ_inter] at e
    by_cases hp : X.partner s₀ = s₀
    · simpa [hp] using e.symm
    · simpa [hp, Finset.sum_pair (Ne.symm hp)] using e.symm
  have hbd : ∀ t i, X.partner (t, i) = (t, i) → i ≠ 3 → n t = 0 := fun t i hp hi => by
    have := hface (t, i)
    rw [if_pos hp] at this
    fin_cases i <;> first | exact absurd rfl hi | simpa [hc] using this
  set G : X.Tet → Finset (Fin 4) → ℝ := fun t s =>
    if (3 : Fin 4) ∈ s then ((X.sign t : ℤ) : ℝ) * n t else 0 with hG
  -- the value does not change along a gluing
  have hstep : ∀ (t : X.Tet) (i : Fin 4) (j k : Fin 3), X.partner (t, i) ≠ (t, i) →
      G t {i.succAbove j, i.succAbove k} = G (X.partner (t, i)).1
        {(X.partner (t, i)).2.succAbove j, (X.partner (t, i)).2.succAbove k} := fun t i j k hp => by
    have h1 := hface (t, i)
    have h2 := X.sign_partner (t, i) hp
    rw [if_neg hp] at h1
    obtain ⟨⟨t', i'⟩, hti⟩ : ∃ s, X.partner (t, i) = s := ⟨_, rfl⟩
    rw [hti] at h1 h2 ⊢
    rcases Int.units_eq_one_or (X.sign t) with ε | ε <;>
      rcases Int.units_eq_one_or (X.sign t') with ε' | ε' <;>
      simp only [hG, hc, ε, ε'] at h1 h2 ⊢ <;>
      fin_cases i <;> fin_cases i' <;>
      simp +decide [Fin.succAbove] at h1 h2 ⊢ <;>
      fin_cases j <;> fin_cases k <;> simp +decide at h1 h2 ⊢ <;> linarith
  refine ⟨Quot.lift (fun x : X.Tet × TetEdge => G x.1 x.2.1) fun x y hxy => by
    obtain ⟨i, j, k, hp, hu, hx, hy⟩ := hxy
    simpa [hu, hx, hy] using hstep x.1 i j k hp, ⟨fun e he => ?_, ?_⟩, fun h0 => ?_⟩
  · simp only [IsInternalEdge, not_forall, not_not] at he
    obtain ⟨t, i, s, hp, his, rfl⟩ := he
    show G t s.1 = 0
    by_cases h3 : (3 : Fin 4) ∈ s.1
    · simp [hG, h3, hbd t i hp fun hi => his (hi ▸ h3)]
    · simp [hG, h3]
  · intro t i _ p q r hp hq hr
    show G t p.1 - G t q.1 + G t r.1 = 0
    fin_cases i <;> simp +decide [hG, hp, hq, hr]
  · refine hL0 (LinearMap.ext fun u => ?_)
    have hn0 : ∀ t, n t = 0 := fun t => by
      have := congrFun h0 (X.edge t e03)
      simpa [edge, hG] using this
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [show (fun j => if t = j then (1 : ℝ) else 0) = Pi.single t 1 from
      funext fun j => by simp [Pi.single_apply, eq_comm], show L (Pi.single t 1) = 0 from hn0 t,
      smul_zero]

/-- The double of a tetrahedron has a 2-cycle, and the complement of the figure-eight knot, which
is admissible, has none. -/
theorem isEdgeCycle_examples :
    (∃ g, doubled.IsEdgeCycle g ∧ g ≠ 0) ∧ ∀ g, figureEight.IsEdgeCycle g → g = 0 := by
  refine ⟨exists_isEdgeCycle_of_not_surjective doubled_dependent.1, fun g hg => ?_⟩
  have cl : ∀ t s t' s', figureEightClass t (s : TetEdge).1 = figureEightClass t' (s' : TetEdge).1 →
      g (figureEight.edge t s) = g (figureEight.edge t' s') := fun t s t' s' h =>
    congrArg g ((figureEight_edge_eq_iff t t' s s').2 h)
  have h3 := hg.2 0 3 (by decide) e12 e02 e01 (by decide) (by decide) (by decide)
  have h2 := hg.2 0 2 (by decide) e13 e03 e01 (by decide) (by decide) (by decide)
  rw [cl 0 e12 0 e02 (by decide), sub_self, zero_add] at h3
  rw [cl 0 e13 0 e02 (by decide), cl 0 e03 0 e01 (by decide), sub_add_cancel] at h2
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, s⟩ := x
    show g (figureEight.edge t s) = 0
    cases hc : figureEightClass t s.1
    · rw [cl t s 0 e02 (by rw [hc]; decide)]; exact h2
    · rw [cl t s 0 e01 (by rw [hc]; decide)]; exact h3

/-- The weights are bounded, so that the damped integrals of a triangulation with independent delta
factors always converge absolutely: convergence is the existence of their limits. -/
theorem isConvergent_iff_tendsto {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : X.Shape) : α.IsConvergent b ↔ Function.Surjective X.faceForms ∧
      ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), ∃ z : ℂ, Filter.Tendsto (fun ε : ℝ =>
        ∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x ∂X.constraintMeasure)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
  refine ⟨fun h => ⟨h.1, fun φ => (h.2.1 φ).2⟩, fun h => ⟨h.1, fun φ => ⟨?_, h.2 φ⟩,
    (AndersenKashaev.parameter_cases hQ hb).1, by simp [hb]⟩⟩
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure h.1
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hc : Continuous fun x => α.integrand b x * φ (X.boundaryValues x) *
      gaussianDamping ε x :=
    ((α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)).mul
      (by unfold gaussianDamping; fun_prop)
  rw [← hmap, integrable_map_measure hc.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  refine AndersenKashaev.integrable_of_norm_le_exp ν (hc.comp continuous_subtype_val)
    (K := M * SchwartzMap.seminorm ℂ 0 0 φ * Real.exp (4 * ε)⁻¹) one_pos fun x => ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hn : ‖x‖ ≤ √(∑ f, (x : X.Face → ℝ) f ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun f => Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun f => (x : X.Face → ℝ) f ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ f))
  rw [Function.comp_apply, norm_mul, norm_mul, mul_assoc (M * _), ← Real.exp_add]
  refine mul_le_mul (mul_le_mul (hM _) (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _) hM0) ?_
    (norm_nonneg _) (by positivity)
  rw [gaussianDamping, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  have hs : 0 ≤ (2 * ε * ‖x‖ - 1) ^ 2 * (4 * ε)⁻¹ :=
    mul_nonneg (sq_nonneg _) (inv_nonneg.2 (by linarith [Set.mem_Ioi.1 hε]))
  have he : (2 * ε * ‖x‖ - 1) ^ 2 * (4 * ε)⁻¹ = ε * ‖x‖ ^ 2 - ‖x‖ + (4 * ε)⁻¹ := by
    field_simp [(Set.mem_Ioi.1 hε).ne']
    ring
  have := mul_le_mul_of_nonneg_left ((Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)).1 hn) (Set.mem_Ioi.1 hε).le
  linarith

/-- The partition function of every admissible triangulation, one with `H₂(X ∖ Δ₀(X); ℤ) = 0` as
on p.9, converges at every shape and every `ℏ > 0`. -/
theorem isConvergent_of_isAdmissible (hX : X.IsAdmissible) {b : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape) : α.IsConvergent b :=
  α.isConvergent_of_isNondegenerate hQ hb hX.isNondegenerate

/-- Property. Where the integral converges absolutely for every test function, the partition function
converges and is the integral. -/
theorem isConvergent_of_integrable {α : X.Shape} {b : ℂ} (hX : Function.Surjective X.faceForms)
    (hb : 0 < b.re) (him : (b + b⁻¹).im = 0)
    (h : ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
      Integrable (fun x => α.integrand b x * φ (X.boundaryValues x)) X.constraintMeasure) :
    α.IsConvergent b ∧ ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), α.partitionFunction b φ =
      ∫ x, α.integrand b x * φ (X.boundaryValues x) ∂X.constraintMeasure :=
  ⟨Shape.IsAbsolutelyConvergent.isConvergent ⟨hX, h, hb, him⟩,
    fun φ => α.partitionFunction_eq_integral (h φ)⟩

open Filter Topology in
/-- Property. The partition function converges exactly when it is a well-defined tempered
distribution: when the delta factors can be multiplied and the damped integrals tend to a tempered
distribution of the variables of the boundary faces, whose values are those of
`Shape.partitionFunction`. -/
theorem isConvergent_iff_temperedDistribution {α : X.Shape} {b : ℂ} :
    α.IsConvergent b ↔ Function.Surjective X.faceForms ∧ 0 < b.re ∧ (b + b⁻¹).im = 0 ∧
      ∃ Z : 𝓢'(X.BoundaryFace → ℝ, ℂ), ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
        α.partitionFunction b φ = Z φ ∧ Tendsto (fun ε : ℝ => ∫ x, α.integrand b x *
          φ (X.boundaryValues x) * gaussianDamping ε x ∂X.constraintMeasure) (𝓝[>] 0) (𝓝 (Z φ)) := by
  refine ⟨fun h => ?_, fun ⟨hX, hb, him, Z, hZ⟩ => ⟨hX, fun φ => ⟨?_, Z φ, (hZ φ).2⟩, hb, him⟩⟩
  · obtain ⟨Z, hZ⟩ := h.exists_temperedDistribution
    exact ⟨h.1, h.2.2.1, h.2.2.2, Z, fun φ => ⟨(hZ φ).limUnder_eq, hZ φ⟩⟩
  · have hbQ : b + b⁻¹ = ((b + b⁻¹).re : ℂ) := Complex.ext rfl him
    have hQ : 0 < (b + b⁻¹).re := add_pos hb (AndersenKashaev.inv_re_pos hb)
    obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hbQ
    obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
    have hφ : Continuous fun x => α.integrand b x * φ (X.boundaryValues x) :=
      (α.continuous_integrand hQ hbQ).mul (φ.continuous.comp continuous_boundaryValues)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine hmap ▸ (integrable_map_measure (hφ.mul (Complex.continuous_ofReal.comp
      (continuous_gaussianDamping ε))).aestronglyMeasurable measurable_subtype_coe.aemeasurable).2 ?_
    exact FurtherProofs.HTriangulationLimit.integrable_mul_gaussianDamping ν
      (L := (LinearMap.ker X.faceForms).subtype) Subtype.val_injective
      (hφ.comp continuous_subtype_val) (fun x => (norm_mul_le _ _).trans (mul_le_mul (hM x)
        (φ.toBoundedContinuousFunction.norm_coe_le_norm _) (norm_nonneg _)
        ((norm_nonneg _).trans (hM x)))) hε

end OrderedTriangulation

end QuantumTeichmuller

end
