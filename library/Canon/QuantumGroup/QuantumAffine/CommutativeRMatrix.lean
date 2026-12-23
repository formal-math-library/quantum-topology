/-
The commutative R-matrix of the quantum loop algebra.
-/
import Canon.Analysis.RationalSeries
import Canon.QuantumGroup.QuantumAffineModule
import Canon.QuantumGroup.TCartanInverse
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# The commutative R-matrix of the quantum loop algebra

For `|q| ≠ 1` the commutative part of the universal R-matrix, with the first factor rotated by
`ζ`, acts on two finite-dimensional modules as a meromorphic solution of
`R(q^(2l) ζ) = A(ζ) R(ζ)`.  The operator `A(ζ)` is the rational function with the expansion
`exp(-∑ m (q_i - q_i⁻¹)(q_j - q_j⁻¹) c_{ij}(q^m) q^(ml) h_{i,m} ⊗ h_{j,-m} ζ^m)` at `ζ = 0`, and
`R` is normalised by the value `q^(-Ω)` at `0`, where its expansion is
`q^(-Ω) exp(-∑ m (q_i - q_i⁻¹)(q_j - q_j⁻¹) c_{ij}(q^m) / (q^(ml) - q^(-ml)) h_{i,m} ⊗ h_{j,-m} ζ^m)`.

## Main definitions

* `QuantumGroup.QuantumAffine.formalRMatrixCoeff C q V W hq hc μ ν n`: the coefficient of `ζ^n` in
  that series on vectors of weights `μ`, `ν`, for `hq : q = exp(πiħ)` and `hc` saying that `(l, c)`
  inverts the `T`-Cartan matrix.
* `QuantumGroup.QuantumAffine.IsCommutativeRMatrix C q ħ l c R`: `R` is this function.
-/

noncomputable section

open Filter Topology TensorProduct

namespace QuantumGroup.QuantumAffine

variable {I : Type*} [Fintype I] (C : CartanDatum I) (q : ℂˣ)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  (W : Type*) [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- The coefficient of `ζ^m` in the exponent of the commutative R-matrix on `V ⊗ W`. -/
def logRMatrixCoeff (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (m : ℕ) :
    Module.End ℂ (V ⊗[ℂ] W) :=
  if hm : m = 0 then 0 else
    -∑ i, ∑ j, ((m : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) *
        ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) *
        (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) * (q : ℂ) ^ ((m : ℤ) * r)) /
        ((q : ℂ) ^ ((m * l : ℕ) : ℤ) - (q : ℂ) ^ (-((m * l : ℕ) : ℤ)))) •
      TensorProduct.map (Algebra.lsmul ℂ ℂ V (h C q i ⟨m, Int.natCast_ne_zero.2 hm⟩))
        (Algebra.lsmul ℂ ℂ W (h C q j ⟨-m, neg_ne_zero.2 (Int.natCast_ne_zero.2 hm)⟩))

/-- The coefficient of `ζ^m` in the logarithm of `A(ζ)` on `V ⊗ W`. -/
def logStepCoeff (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (m : ℕ) :
    Module.End ℂ (V ⊗[ℂ] W) :=
  if hm : m = 0 then 0 else
    -∑ i, ∑ j, ((m : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) *
        ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) *
        (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) * (q : ℂ) ^ ((m : ℤ) * r)) *
        (q : ℂ) ^ (m * l)) •
      TensorProduct.map (Algebra.lsmul ℂ ℂ V (h C q i ⟨m, Int.natCast_ne_zero.2 hm⟩))
        (Algebra.lsmul ℂ ℂ W (h C q j ⟨-m, neg_ne_zero.2 (Int.natCast_ne_zero.2 hm)⟩))

/-- The operator `A(ζ)` of the `q`-difference equation on `V ⊗ W`: the value at `ζ` of the
rational function with the expansion `exp (∑ m, logStepCoeff m ζ^m)` at `0`, found as a function
of `ζ⁻¹` with this expansion at infinity. -/
def stepOperator (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (ζ : ℂ) : Module.End ℂ (V ⊗[ℂ] W) :=
  1 + RationalSeries.value (fun n : ℕ => expCoeff (logStepCoeff C q V W l c) (n + 1)) ζ⁻¹

/-- The invariant form `(μ, ν)` of two weights for which `(α_i, α_j) = d_i a_ij`, computed from
`c(1) / l`: when `(l, c)` inverts the `T`-Cartan matrix this is the inverse of the symmetrised
Cartan matrix `(d_i a_ij)`. -/
def weightForm (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (μ ν : I → ℤ) : ℂ :=
  ∑ i, ∑ j, (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l *
    ((C.d i : ℂ) * μ i) * ((C.d j : ℂ) * ν j)

/-- The coefficient of `ζ^n` in the **formal commutative R-matrix** `R⁰(ζ)` of the quantum loop
algebra at `q = exp(πiħ)`, acting on the tensor product of vectors of weights `μ` in `V` and `ν` in
`W`: the scalar `q^(-(μ,ν))`, which is `q^(-Ω)` there for `Ω` the Casimir tensor of the Cartan
subalgebra and `(μ, ν)` the invariant form, times the coefficient of `ζ^n` in
`exp(∑ m, logRMatrixCoeff m ζ^m)`, where `(l, c)` inverts the `T`-Cartan matrix of `C`; all such
pairs give the same coefficients off the unit circle.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.36
Convention: the first factor is rotated by `ζ`, so the degree `m` comes with `ζ^m`; `q^(-Ω)` is taken on a pair of weights, `Ω` giving `(μ, ν)`; the source assumes that no `q^(ml)` equals `q^(-ml)`, and where one does that term of the exponent is `0`. -/
@[nolint unusedArguments]
def formalRMatrixCoeff [DecidableEq I] {ħ : ℂ}
    (_hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) {l : ℕ}
    {c : I → I → LaurentPolynomial ℤ} (_hc : C.IsTCartanInverse l c) (μ ν : I → ℤ) (n : ℕ) :
    Module.End ℂ (V ⊗[ℂ] W) :=
  Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) •
    expCoeff (logRMatrixCoeff C q V W l c) n

variable {V W}

/-- The function `R` is the **commutative R-matrix** of the quantum loop algebra at `q = exp(πiħ)`
on `V ⊗ W`: a meromorphic solution of `R(q^(2l) ζ) = A(ζ) R(ζ)`, `A` the operator `stepOperator`,
normalised at `ζ = 0`, where on a pair of weight vectors it has the expansion with the
coefficients `formalRMatrixCoeff`; here `|q| ≠ 1`, `V` and `W` are finite-dimensional of type `1`,
and `(l, c)` inverts the `T`-Cartan matrix of `C`.  Of the source's two normalised solutions it is
the one regular at `ζ = 0`, which p.38 equates there with the formula of p.36.  Its value `q^(-Ω)`
at `0` is also the limit of the monodromy of the Yangian equation with coefficient `1 + ħΩ/s + …`
(p.28); the pair `(l, c)` is as in `QuantumGroup.CartanDatum.IsTCartanInverse`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.36
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.38
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.37
Convention: at 0 the value is q^(-Ω), as in p.36's formula, not p.38's q^Ω (they clash; only q^(-Ω) makes flip∘R a morphism); R is the solution regular at 0, given by its whole expansion; A is given by its expansion at 0, not p.37's integral; any (l, c) inverting the T-Cartan matrix may be used. -/
structure IsCommutativeRMatrix [DecidableEq I] (ħ : ℂ) (l : ℕ) (c : I → I → LaurentPolynomial ℤ)
    (R : ℂ → Module.End ℂ (V ⊗[ℂ] W)) : Prop where
  /-- The parameter. -/
  q_eq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)
  /-- The parameter is off the unit circle. -/
  norm_ne_one : ‖(q : ℂ)‖ ≠ 1
  /-- The modules are finite-dimensional. -/
  finiteDimensional : Module.Finite ℂ V ∧ Module.Finite ℂ W
  /-- The modules have type `1`: `c^{1/2} = 1`, and weight vectors span. -/
  isTypeOne : IsTypeOne C q V ∧ IsTypeOne C q W
  /-- The coefficients invert the `T`-Cartan matrix: `B(T)⁻¹ = c(T) / [l]_T`. -/
  isTCartanInverse : C.IsTCartanInverse l c
  /-- The coefficients are meromorphic. -/
  meromorphic (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W) :
    MeromorphicOn (fun ζ => φ (R ζ t)) Set.univ
  /-- The q-difference equation, off a discrete set. -/
  eq_step : ∀ᶠ ζ in codiscrete ℂ,
    R ((q : ℂ) ^ (2 * l) * ζ) = stepOperator C q V W l c ζ * R ζ
  /-- The normalisation at `0`: the expansion there, with constant term `q^(-(μ,ν))`. -/
  hasSum_expansion (μ ν : I → ℤ) (v : V) (hv : v ∈ weightSpace C q V μ) (w : W)
      (hw : w ∈ weightSpace C q W ν) (φ : Module.Dual ℂ (V ⊗[ℂ] W)) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
      (fun n : ℕ => φ (formalRMatrixCoeff C q V W q_eq isTCartanInverse μ ν n (v ⊗ₜ w)) * ζ ^ n)
      (φ (R ζ (v ⊗ₜ w)))

end QuantumGroup.QuantumAffine

end
