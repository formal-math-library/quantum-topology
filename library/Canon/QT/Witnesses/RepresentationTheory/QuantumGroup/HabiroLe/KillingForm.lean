import Canon.RepresentationTheory.QuantumGroup.HabiroLe.KillingForm
import Mathlib.Algebra.Polynomial.Basis

noncomputable section

open PowerSeries

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.HabiroLe.KillingForm

variable (k : Type*) [Field k]

/-- The monomials `xⁿ` form a topological basis of `k[x][[h]]` (the identity `A[[h]] ≅ A[[h]]`
for `A = k[x]` with its monomial basis). -/
theorem isTopologicalBasis_monomial :
    Module.IsTopologicalBasis (k := k)
      (fun n : ℕ => PowerSeriesModule.const (k := k) (Polynomial.X ^ n : Polynomial k)) :=
  ⟨Polynomial k, inferInstance, inferInstance, Polynomial.basisMonomials k, LinearEquiv.refl _ _,
    fun n => by simp [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]⟩

/-- The factors `a(n) = hⁿ` are 0-convergent: `hⁿ ∈ (h)ᴺ` for `n ≥ N`. -/
theorem isZeroConvergent_X_pow :
    PowerSeries.IsZeroConvergent k (fun n : ℕ => (X : PowerSeries k) ^ n) := by
  intro N
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  by_contra h
  apply hn
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.2 (pow_dvd_pow X (not_lt.1 h))

/-- The dilatation triple of `k[x][[h]]`, `e(n) = xⁿ`, `a(n) = hⁿ`, `√a(n) = (√h)ⁿ`: the rank-one
Cartan case of Habiro–Lê's `a(n) = h^{‖n‖}` (§4.3–4.4). -/
def polyTriple : TopologicalDilatationTriple k (PowerSeriesModule k (Polynomial k)) ℕ where
  basis n := PowerSeriesModule.const (Polynomial.X ^ n)
  isTopologicalBasis := isTopologicalBasis_monomial k
  dil n := X ^ n
  dil_ne_zero n := pow_ne_zero n X_ne_zero
  dil_zeroConvergent := isZeroConvergent_X_pow k
  sqrtDil n := SqrtPowerSeries.sqrtH k ^ n
  sqrtDil_sq n := by
    rw [map_pow, ← pow_mul, mul_comm, pow_mul]
    exact congrArg (· ^ n) (expand_X 2 two_ne_zero).symm

end QT.Witnesses.RepresentationTheory.QuantumGroup.HabiroLe.KillingForm

