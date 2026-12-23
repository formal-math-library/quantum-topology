/-
The abelian qKZ equations of the Yangian and their canonical solutions.
-/
import Canon.AlgebraicGeometry.Analytic.Moishezon
import Canon.QuantumGroup.QuantumAffine.CommutativeRMatrix
import Canon.QuantumGroup.Yangian.CommutativeRMatrix
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements.TensorFactors
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The abelian qKZ equations of the Yangian

On finite-dimensional modules `V_1, …, V_n` over the Yangian the commutative R-matrices `R^{0,ε}` of
the pairs of modules define an integrable system of difference equations `F(s + e_i) = A_i(s) F(s)`
for a meromorphic function `F` of `n` variables with values in the endomorphisms of
`V_1 ⊗ ⋯ ⊗ V_n`.  For each permutation `σ` the system has one fundamental solution with a given
asymptotic behaviour as `Re (s_i - s_j) → ∞` for all `i` that precede `j` in the order
`σ(1), …, σ(n)`.

## Main definitions

* `FurtherNotions.IsAbelianQKZSolution C ħ l b ε F`: the function `F` solves the abelian qKZ equations.
* `FurtherNotions.IsCanonicalQKZSolution C ħ l b ε σ F`: it is their canonical solution `Φ_σ`.
-/

noncomputable section

open Filter MeasureTheory PiTensorProduct QuantumGroup TensorProduct Topology

namespace FurtherNotions

variable {n : ℕ} {V : Fin n → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]

/-- The coefficient `A_i(s)` of the qKZ equations for a family of R-matrices `R_{ij}`, `i < j`:
`R_{i-1,i}(s_{i-1} - s_i - 1)⁻¹ ⋯ R_{1,i}(s_1 - s_i - 1)⁻¹ R_{i,n}(s_i - s_n) ⋯
R_{i,i+1}(s_i - s_{i+1})`. -/
def qkzCoeff (R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)) (i : Fin n) (s : Fin n → ℂ) :
    Module.End ℂ (⨂[ℂ] k, V k) :=
  ((List.finRange n).reverse.map fun j =>
    if h : j < i then Ring.inverse (onFactors h.ne (R j i (s j - s i - 1))) else 1).prod *
  ((List.finRange n).reverse.map fun j =>
    if h : i < j then onFactors h.ne (R i j (s i - s j)) else 1).prod

/-- The domain `Σ^ε(σ)` of a permutation `σ` and a sign `ε` (`+` for `true`), for `ħ` that is not
real and a bound `M` for what is large: the points `s` of `ℂⁿ` where `Re (s_i - s_j) > M` for all
`i`, `j` with `σ⁻¹(i) < σ⁻¹(j)`, and also `Re ((s_i - s_j) / ν) > M` if `Re (εħ) < 0` and `i < j` or
`Re (εħ) > 0` and `i > j`.  Here `ν = -i Im(ħ) ħ` is perpendicular to `ħ` and has a positive real
part. -/
def qkzDomain (ħ : ℂ) (ε : Bool) (σ : Equiv.Perm (Fin n)) (M : ℝ) : Set (Fin n → ℂ) :=
  {s | ∀ i j, σ.symm i < σ.symm j → M < (s i - s j).re ∧
    ((if i < j then 1 else -1) * (if ε then 1 else -1) * ħ.re < 0 →
      M < ((s i - s j) / (-Complex.I * ħ.im * ħ)).re)}

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ħ : ℂ)
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]

/-- The function `F` of `n` complex variables, with values in the endomorphisms of
`V_1 ⊗ ⋯ ⊗ V_n`, solves the **abelian qKZ equations** of the finite-dimensional modules
`V_1, …, V_n` over the Yangian: it is meromorphic, and `F(s + e_i) = A_i(s) F(s)` for every `i`,
where `A_i(s)` is `qkzCoeff` for the commutative R-matrices `R^{0,ε}` of the modules.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.41
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.10
Convention: an equation of meromorphic functions of several variables holds at almost every point; the sign `ε` is `+` for `true`, and `(l, b)` is any pair that inverts the `T`-Cartan matrix. -/
structure IsAbelianQKZSolution (l : ℕ) (b : I → I → LaurentPolynomial ℤ) (ε : Bool)
    (F : (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)) : Prop where
  /-- The modules are finite-dimensional. -/
  finiteDimensional (k : Fin n) : Module.Finite ℂ (V k)
  /-- The function is meromorphic. -/
  meromorphic (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) (t : ⨂[ℂ] k, V k) :
    Manifold.IsMeromorphic (Fin n → ℂ) fun s => φ (F s t)
  /-- The difference equations for the commutative R-matrices. -/
  equation : ∃ R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j),
    (∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l b ε (R i j)) ∧
      ∀ i, ∀ᵐ s : Fin n → ℂ, F (s + Pi.single i 1) = qkzCoeff R i s * F s

/-- The invariant form of the weights `∑ x_i α_i` and `∑ y_i α_i`, for which
`(α_i, α_j) = d_i a_ij`. -/
def rootForm (x y : I → ℂ) : ℂ :=
  ∑ i, ∑ j, x i * C.pairing i j * y j

/-- The function `F` is the **canonical fundamental solution** `Φ_σ` of the abelian qKZ equations
for the permutation `σ`: its values commute with the Cartan subalgebra on each factor, as those of
the coefficients do, and in the domain `qkzDomain` of `σ` it is holomorphic and invertible and a
function that tends to `1` times the product of the `(s_i - s_j)^(ħΩ_{ij})` over the pairs with
`σ⁻¹(i) < σ⁻¹(j)`.  Here `Ω` is the Casimir tensor of the Cartan subalgebra, so `Ω_{ij}` is
`(μ_i, μ_j)` on the tensor product of vectors of weights `μ_1, …, μ_n`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.42
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.41
Convention: `ħ` is not real, as from p.40 on; `1 + O(1)` tends to `1` as all real parts that the source takes large tend to infinity; this fixes `Φ_σ`, as it commutes with the Cartan subalgebra on each factor, which is asked for: else `F(1+N)`, `N` constant, can do the same; `Z^ε(σ)` is `Σ^ε(σ)`. -/
structure IsCanonicalQKZSolution (l : ℕ) (b : I → I → LaurentPolynomial ℤ) (ε : Bool)
    (σ : Equiv.Perm (Fin n)) (F : (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)) : Prop extends
    IsAbelianQKZSolution C ħ l b ε F where
  /-- The parameter is not real. -/
  im_ne_zero : ħ.im ≠ 0
  /-- The values commute with the Cartan subalgebra on each factor. -/
  commute (k : Fin n) (i : I) : ∀ᵐ s, Commute (F s) (PiTensorProduct.map
    (Function.update (fun _ => LinearMap.id) k (Yangian.xiOp C ħ (V k) i 0)))
  /-- In the domain the function is holomorphic and invertible. -/
  analyticAt_isUnit : ∃ M, ∀ s ∈ qkzDomain ħ ε σ M, IsUnit (F s) ∧
    ∀ (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) (t : ⨂[ℂ] k, V k), AnalyticAt ℂ (fun s => φ (F s t)) s
  /-- The asymptotics in the domain, on vectors of weights `∑ x_ki α_i`. -/
  tendsto (x : Fin n → I → ℂ) (v : ∀ k, V k)
    (hv : ∀ k, v k ∈ Yangian.weightSpace C ħ (V k) fun i => ∑ j, C.cartan i j * x k j)
    (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) :
    Tendsto (fun s => (∏ i, ∏ j, if σ.symm i < σ.symm j then
        (s i - s j) ^ (-ħ * rootForm C (x i) (x j)) else 1) * φ (F s (tprod ℂ v)))
      (⨅ M, 𝓟 (qkzDomain ħ ε σ M)) (𝓝 (φ (tprod ℂ v)))

end FurtherNotions

end
