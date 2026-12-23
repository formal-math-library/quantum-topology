/-
Tests for the formal parallel transport of the Knizhnik–Zamolodchikov connection.
-/
import Canon.Published2.KZ.FormalTransport
import Canon.Published2.KZ.Connection.Sanity
import Canon.KZ.Holonomy.Sanity
import Canon.Lemmas.Links2.KZ.IteratedIntegral
import Canon.Lemmas.Links2.KZ.TwoCircles

/-!
# Tests for `Published2.KZ.formalTransport`

The transport over an interval of length zero and along a constant path is `1`. Its terms of degree
one and two are computed: of two factors the later one stands on the left. For a smooth path the
transport solves the differential equation of the connection. When the second of two points turns
once round the first, the transport is the exponential of the operator.

On a tensor power `V^{⊗n}` the transport of a vector is a horizontal section of the
Knizhnik–Zamolodchikov equations of the library.  In the opposite algebra the transport has the
terms of the holonomy series of the library.
-/

namespace Published2.KZ.FormalTransportSanity

open scoped TensorProduct
open KnizhnikZamolodchikov (configurationSpace)

section General

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (T : {p : Fin n × Fin n // p.1 < p.2} → A)

/-- The transport has the constant term `1`. -/
theorem coeff_zero (γ : ℝ → Fin n → ℂ) (a t : ℝ) :
    PowerSeries.coeff 0 (formalTransport T γ a t) = 1 := by
  simp [formalTransport, _root_.KZ.seriesTerm, _root_.KZ.iteratedIntegral]

/-- The term of degree one is the integral of the form. -/
theorem coeff_one (γ : ℝ → Fin n → ℂ) (a t : ℝ) :
    PowerSeries.coeff 1 (formalTransport T γ a t) =
      ∑ p, (∫ s in a..t, _root_.KZ.pullbackCoeff n γ p s) • T p := by
  rw [formalTransport, PowerSeries.coeff_mk, unop_seriesTerm,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) {p : Fin n × Fin n // p.1 < p.2}).symm]
  simp [_root_.KZ.iteratedIntegral]

/-- In the term of degree two the factor of the later time stands on the left. -/
theorem coeff_two (γ : ℝ → Fin n → ℂ) (a t : ℝ) :
    PowerSeries.coeff 2 (formalTransport T γ a t) =
      ∑ p, ∑ q, (∫ u in a..t, (∫ s in a..u, _root_.KZ.pullbackCoeff n γ p s) *
        _root_.KZ.pullbackCoeff n γ q u) • (T q * T p) := by
  rw [formalTransport, PowerSeries.coeff_mk, unop_seriesTerm,
    ← Equiv.sum_comp (finTwoArrowEquiv _).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp [_root_.KZ.iteratedIntegral, Fin.init, List.ofFn_succ]

/-- The transport over an interval of length zero is `1`. -/
theorem formalTransport_self (γ : ℝ → Fin n → ℂ) (a : ℝ) : formalTransport T γ a a = 1 := by
  ext k
  rcases k with _ | k
  · rw [coeff_zero, PowerSeries.coeff_zero_one]
  · rw [formalTransport, PowerSeries.coeff_mk, unop_seriesTerm, PowerSeries.coeff_one,
      if_neg k.succ_ne_zero]
    simp [_root_.KZ.iteratedIntegral]

/-- The transport along a constant path is `1`. -/
theorem formalTransport_const (z : Fin n → ℂ) (a t : ℝ) :
    formalTransport T (fun _ => z) a t = 1 := by
  have h0 : _root_.KZ.pullbackCoeff n (fun _ => z) = fun _ _ => 0 := by
    funext p s
    simp [_root_.KZ.pullbackCoeff]
  ext k
  rcases k with _ | k
  · rw [coeff_zero, PowerSeries.coeff_zero_one]
  · rw [formalTransport, PowerSeries.coeff_mk, unop_seriesTerm, PowerSeries.coeff_one,
      if_neg k.succ_ne_zero]
    simp [_root_.KZ.iteratedIntegral, h0]

/-- The coefficients of the form are continuous along a continuously differentiable path of distinct
points. -/
theorem continuous_pullbackCoeff {γ : ℝ → Fin n → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hd : ∀ s, γ s ∈ configurationSpace n) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    Continuous (_root_.KZ.pullbackCoeff n γ p) := by
  have h1 : Continuous (deriv γ) := (contDiff_one_iff_deriv.1 hγ).2
  have h2 : ∀ i, Continuous fun s => deriv γ s i := fun i => (continuous_apply i).comp h1
  have h3 : ∀ i, Continuous fun s => γ s i := fun i => (continuous_apply i).comp hγ.continuous
  exact continuous_const.mul (((h2 _).sub (h2 _)).div ((h3 _).sub (h3 _)) fun s =>
    sub_ne_zero.2 (hd s _ _ p.2.ne))

/-- Along a continuously differentiable path of distinct points the transport solves the equation
`dI/dt = ħ ω(γ') I`: the derivative of the coefficient of `ħ ^ (k + 1)` is the form on the velocity
times the coefficient of `ħ ^ k`. -/
theorem hasDerivAt_coeff_succ {γ : ℝ → Fin n → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hd : ∀ s, γ s ∈ configurationSpace n) (a t : ℝ) (k : ℕ) (φ : Module.Dual ℂ A) :
    HasDerivAt (fun s => φ (PowerSeries.coeff (k + 1) (formalTransport T γ a s)))
      (φ ((∑ p : {p : Fin n × Fin n // p.1 < p.2}, ((2 * Real.pi * Complex.I)⁻¹ *
        KnizhnikZamolodchikov.oneForm p.1.1 p.1.2 p.2.ne ⟨γ t, hd t⟩ (deriv γ t)) • T p) *
          PowerSeries.coeff k (formalTransport T γ a t))) t := by
  have h := hasDerivAt_unop_seriesTerm (continuous_pullbackCoeff hγ hd) T a t k φ
  simpa only [formalTransport, PowerSeries.coeff_mk,
    _root_.KZ.HolonomySanity.pullbackCoeff_eq_oneForm n γ _ t (hd t)] using h

/-- When the second of two points turns once round the first, the transport is the exponential of
the operator. -/
theorem coeff_circle {A : Type*} [Ring A] [Algebra ℂ A] (T : A) (k : ℕ) :
    PowerSeries.coeff k (formalTransport (fun _ => T) _root_.KZ.HolonomySanity.circle 0 1) =
      (k.factorial : ℂ)⁻¹ • T ^ k := by
  have h1 : (Finset.univ : Finset (Fin k → {p : Fin 2 × Fin 2 // p.1 < p.2})) =
      {fun _ => ⟨(0, 1), by decide⟩} := Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_univ _, fun w _ => funext fun i =>
      (by decide : ∀ q : {p : Fin 2 × Fin 2 // p.1 < p.2}, q = ⟨(0, 1), zero_lt_one⟩) (w i)⟩
  have hf : _root_.KZ.pullbackCoeff 2 _root_.KZ.HolonomySanity.circle ⟨(0, 1), by decide⟩ =
      fun _ => 1 := funext (_root_.KZ.HolonomySanity.pullbackCoeff_circle _)
  rw [formalTransport, PowerSeries.coeff_mk, unop_seriesTerm, h1, Finset.sum_singleton]
  simp only [hf]
  rw [_root_.KZ.HolonomySanity.iteratedIntegral_const_one]
  simp [List.ofFn_const]

/-- Three points, the first and the third turning round the second, with operators that do not
commute: the term of degree two. -/
theorem coeff_two_twoCircles :
    PowerSeries.coeff 2 (formalTransport twoUnits twoCircles 0 1) = !![1 / 6, 0; 0, 1 / 3] :=
  (coeff_two twoUnits twoCircles 0 1).trans sum_twoCircles

/-- In the opposite algebra the transport has the terms of the holonomy series, which has the
earlier times on the left. -/
theorem coeff_op_pairGen (n : ℕ) (γ : ℝ → Fin n → ℂ) (k : ℕ) :
    PowerSeries.coeff k
        (formalTransport (fun p => MulOpposite.op (_root_.KZ.pairGen n p)) γ 0 1) =
      MulOpposite.op (GradedCompletion.component
        (ChordDiagram.DrinfeldKohnoLieAlgebra.envelopingPart ℂ n) k
          (_root_.KZ.holonomySeries n γ)) := by
  rw [GradedCompletion.component_apply]
  change _ = MulOpposite.op (PowerSeries.coeff k (PowerSeries.mk fun k =>
    _root_.KZ.seriesTerm (_root_.KZ.pullbackCoeff n γ) (_root_.KZ.pairGen n) 0 1 k))
  rw [formalTransport, PowerSeries.coeff_mk, PowerSeries.coeff_mk, unop_seriesTerm,
    _root_.KZ.seriesTerm, Finset.op_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MulOpposite.op_smul, MulOpposite.op_list_prod, List.map_ofFn]
  rfl

end General

section TensorPower

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- On a tensor power `V^{⊗n}` the transport of a vector, for the operators of a symmetric
invariant tensor, is a horizontal section of the Knizhnik–Zamolodchikov equations for formal
`ħ`. -/
theorem isFormalHorizontal {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    {γ : ℝ → Fin n → ℂ} (hγ : ContDiff ℝ 1 γ) (hd : ∀ s, γ s ∈ configurationSpace n) (a : ℝ)
    (v : ⨂[ℂ]^n V) :
    _root_.KZ.IsFormalHorizontal V t γ fun m s => PowerSeries.coeff m
      (formalTransport (fun p => pairOperator V t p.1.1 p.1.2 p.2.ne) γ a s) v := by
  intro φ s
  refine ⟨?_, fun m => ?_⟩
  · simpa only [coeff_zero] using hasDerivAt_const s (φ ((1 : Module.End ℂ (⨂[ℂ]^n V)) v))
  · have h := hasDerivAt_coeff_succ (fun p => pairOperator V t p.1.1 p.1.2 p.2.ne) hγ hd a s m
      (φ ∘ₗ LinearMap.applyₗ v)
    have hv : deriv γ s = fun b => deriv (γ · b) s :=
      deriv_pi fun b => differentiableAt_pi.1 (hγ.differentiable one_ne_zero s) b
    have e : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, ((2 * Real.pi * Complex.I)⁻¹ *
        KnizhnikZamolodchikov.oneForm p.1.1 p.1.2 p.2.ne ⟨γ s, hd s⟩ (deriv γ s)) •
          pairOperator V t p.1.1 p.1.2 p.2.ne = _root_.KZ.pathOperator V t γ s := by
      rw [← one_smul ℂ (_root_.KZ.pathOperator V t γ s),
        ← ConnectionSanity.connectionForm_velocity V 1 ht γ s (hd s), ← hv, connectionForm,
        LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [LinearMap.smulRight_apply, smul_smul, one_div]; rfl
    rw [e] at h
    exact h

end TensorPower

end Published2.KZ.FormalTransportSanity
