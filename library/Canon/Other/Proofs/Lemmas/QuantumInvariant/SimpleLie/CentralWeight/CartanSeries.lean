import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistFunctional
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RootExtension

/-!
# The Cartan Laurent ring inside the Cartan part of the core subalgebra

The Cartan part of the core subalgebra consists of the series in `t = √ℏ` whose coefficients are
polynomials in `Y i = t d_i λ_i`, `λ` the weight at which they are evaluated: the rescaled
monomial of index `(0, κ, 0)` is `Y ^ κ`. A weight function in the Cartan Laurent ring of the
root lattice, read at `x = λ + ρ` at `q = exp (t ^ 2)`, has such a series, since
`q ^ (λ | y) = exp (t ∑ y_i Y_i)`. The series of the products `∏ (q ^ j e^β - 1)` of `M` factors
are divisible by `t ^ M`.

## Main definitions

* `Canon.FormalQuantumGroup.rootParameter`: the parameter `q = exp (t ^ 2)`.
* `Canon.CartanDatum.cartanSeries`: the series of a weight function.
* `Canon.FormalQuantumGroup.cartanEval`: evaluation of such series at a weight.

## Main statements

* `Canon.CartanDatum.cartanEval_cartanSeries`: the evaluation is the value at the weight.
* `Canon.CartanDatum.X_pow_dvd_cartanSeries_of_mem_rootPochhammerIdeal`
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k]

/-- The value at the weight `μ`, given by the numbers `(μ | α_i)`, of a series in `t` whose
coefficients are polynomials in `Y i = t (μ | α_i)`. -/
def cartanEval (μ : I → k) :
    PowerSeries (MvPolynomial I k) →ₐ[k] PowerSeries k :=
  HAdic.extend (MvPolynomial.aeval fun i ↦ C (μ i) * PowerSeries.X)

variable (k) in
/-- The parameter `q = exp ℏ = exp (t ^ 2)` in series in `t = √ℏ`. -/
def rootParameter [Algebra ℚ k] : (PowerSeries k)ˣ :=
  Units.map (HAdic.squareParameter (k := k) (A := k)).toRingHom.toMonoidHom
    (QuantumGroup.formalExp (1 : k))

/-- A power of the parameter is the exponential of the integer times `t ^ 2`. -/
lemma rootParameter_zpow (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℤ) :
    ((rootParameter k ^ n : (PowerSeries k)ˣ) : PowerSeries k) =
      HAdic.squareParameter (k := k) (QuantumGroup.formalExp (n : k) : PowerSeries k) := by
  rw [rootParameter, ← map_zpow, ← QuantumGroup.formalExp_intCast_mul, mul_one]
  rfl

/-- The constant term of a power of the parameter is one. -/
lemma constantCoeff_rootParameter_zpow (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℤ) :
    constantCoeff ((rootParameter k ^ n : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
  rw [rootParameter_zpow, ← coeff_zero_eq_constantCoeff_apply, HAdic.coeff_squareParameter]
  simp [QuantumGroup.formalExp, coeff_rescale]

/-- Series with scalar coefficients evaluate to themselves. -/
lemma cartanEval_map_C (μ : I → k) (u : PowerSeries k) :
    cartanEval μ (PowerSeries.map MvPolynomial.C u) = u := by
  ext N
  rw [cartanEval, HAdic.coeff_extend, Finset.sum_eq_single (N, 0)]
  · simp
  · intro p hp hne
    have : p.2 ≠ 0 := fun h ↦
      hne (Prod.ext (by simpa [h] using Finset.HasAntidiagonal.mem_antidiagonal.1 hp) h)
    simp [coeff_C, this]
  · simp

/-- The exponential of a linear polynomial evaluates to the exponential of its value. -/
lemma cartanEval_expSeries [Algebra ℚ k] (μ : I → k) {L : MvPolynomial I k} {c : k}
    (hL : MvPolynomial.aeval (fun i ↦ C (μ i) * PowerSeries.X) L = C c * PowerSeries.X) :
    cartanEval μ (expSeries (k := k) L) =
      HAdic.squareParameter (k := k) (QuantumGroup.formalExp c : PowerSeries k) := by
  ext N
  have e : ∀ p m : ℕ, coeff m (MvPolynomial.aeval (fun i ↦ C (μ i) * PowerSeries.X)
      (coeff p (expSeries (k := k) L))) =
      if m = p then algebraMap ℚ k ((p.factorial : ℚ)⁻¹) * c ^ p else 0 := fun p m ↦ by
    rw [expSeries, coeff_mk, map_smul, map_pow, hL, mul_pow, ← map_pow, map_smul,
      coeff_C_mul_X_pow, smul_eq_mul, mul_ite, mul_zero]
  rw [cartanEval, HAdic.coeff_extend, HAdic.coeff_squareParameter]
  simp only [e]
  have hexp : ∀ p, coeff p (QuantumGroup.formalExp c : PowerSeries k) =
      algebraMap ℚ k ((p.factorial : ℚ)⁻¹) * c ^ p := fun p ↦ by
    simp [QuantumGroup.formalExp, coeff_rescale, mul_comm]
  rcases N.even_or_odd' with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), Nat.mul_div_cancel_left m two_pos, hexp,
      Finset.sum_eq_single (m, m)]
    · rw [if_pos rfl]
    · intro p hp hne
      refine if_neg fun h ↦ hne ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      exact Prod.ext (by omega) (by omega)
    · simp [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  · rw [if_neg (by simp), Finset.sum_eq_zero fun p hp ↦ if_neg fun h ↦ ?_]
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    omega

end Canon.FormalQuantumGroup

namespace Canon.CartanDatum

open FormalQuantumGroup AddMonoidAlgebra

variable {I : Type*} [Fintype I] (D : CartanDatum I) (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The linear polynomial `∑ y i Y i` of an element of the root lattice. -/
def cartanLinear (y : I →₀ ℤ) : MvPolynomial I k := ∑ i, (y i : k) • MvPolynomial.X i

/-- The series `q ^ (ρ | y) exp (t ∑ y i Y i)` of the weight function `x ↦ q ^ (x | y)`. -/
def cartanExp : Multiplicative (I →₀ ℤ) →* PowerSeries (MvPolynomial I k) where
  toFun y := PowerSeries.map MvPolynomial.C
      ((rootParameter k ^ D.weightPairing D.weylVector y.toAdd : (PowerSeries k)ˣ) : PowerSeries k)
      * expSeries (k := k) (cartanLinear k y.toAdd)
  map_one' := by simp [cartanLinear, expSeries_zero_eq_one]
  map_mul' x y := by
    rw [toAdd_mul, map_add, zpow_add, Units.val_mul, map_mul,
      show cartanLinear k (x.toAdd + y.toAdd) = cartanLinear k x.toAdd + cartanLinear k y.toAdd by
        simp [cartanLinear, add_smul, Finset.sum_add_distrib],
      expSeries_add_of_commute (Commute.all _ _)]
    ring

/-- The series, in the Cartan part of the core subalgebra, of a weight function: the unique one
whose value at every weight `λ` is the value of the function at `λ + ρ`. -/
def cartanSeries : AddMonoidAlgebra (PowerSeries k) (I →₀ ℤ) →ₐ[PowerSeries k]
    PowerSeries (MvPolynomial I k) :=
  AddMonoidAlgebra.lift (PowerSeries k) (PowerSeries (MvPolynomial I k)) (I →₀ ℤ) (D.cartanExp k)

variable {D k}

lemma cartanSeries_single (y : I →₀ ℤ) (c : PowerSeries k) :
    D.cartanSeries k (single y c) = PowerSeries.map MvPolynomial.C c *
      (PowerSeries.map MvPolynomial.C
        ((rootParameter k ^ D.weightPairing D.weylVector y : (PowerSeries k)ˣ) : PowerSeries k) *
        expSeries (k := k) (cartanLinear k y)) := by
  rw [cartanSeries, AddMonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

/-- The value of the series at a weight `λ` is the value of the weight function at `λ + ρ`. -/
theorem cartanEval_cartanSeries (l : I → ℤ) (f : AddMonoidAlgebra (PowerSeries k) (I →₀ ℤ)) :
    cartanEval (fun i ↦ ((D.d i * l i : ℤ) : k)) (D.cartanSeries k f) =
      D.weightValue (rootParameter k) (l + D.weylVector) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single y c =>
    have hw : ∀ x : I → ℤ, D.weightPairing x y = ∑ i, y i * (D.d i * x i) := fun x ↦ by
      rw [weightPairing, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    have hL : MvPolynomial.aeval
        (fun i ↦ C ((D.d i * l i : ℤ) : k) * (PowerSeries.X : PowerSeries k)) (cartanLinear k y) =
        C (D.weightPairing l y : k) * PowerSeries.X := by
      simp [cartanLinear, hw, Finset.sum_mul, PowerSeries.smul_eq_C_mul, mul_assoc]
    rw [cartanSeries_single, map_mul, map_mul, cartanEval_map_C, cartanEval_map_C,
      cartanEval_expSeries _ hL, weightValue_single, ← rootParameter_zpow, ← Units.val_mul,
      ← zpow_add, hw l, hw D.weylVector, hw (l + D.weylVector), ← Finset.sum_add_distrib]
    congr 4
    ext i
    simp only [Pi.add_apply]
    ring

/-- The series of a product of length `M` is divisible by `t ^ M`. -/
theorem X_pow_dvd_cartanSeries_of_mem_rootPochhammerIdeal {M : ℕ}
    {f : AddMonoidAlgebra (PowerSeries k) (I →₀ ℤ)}
    (hf : f ∈ D.rootPochhammerIdeal (rootParameter k) M) :
    (PowerSeries.X : PowerSeries (MvPolynomial I k)) ^ M ∣ D.cartanSeries k f := by
  suffices D.rootPochhammerIdeal (rootParameter k) M ≤
      (Ideal.span {(PowerSeries.X : PowerSeries (MvPolynomial I k)) ^ M}).comap (D.cartanSeries k)
    from Ideal.mem_span_singleton.1 (this hf)
  rw [rootPochhammerIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
  simp only [CartanDatum.rootPochhammer, map_prod]
  conv_lhs => rw [← Finset.card_range M, ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ ?_
  rw [X_dvd_iff, map_sub, map_sub, map_one, map_one, cartanSeries_single, map_mul, map_mul,
    ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, ← coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_rootParameter_zpow, ← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast,
    constantCoeff_rootParameter_zpow]
  simp [expSeries]

end Canon.CartanDatum

end
