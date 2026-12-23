/-
The operators of the Gautam–Toledano Laredo functor on a module over a Yangian.
-/
import Canon.QuantumGroup.QuantumAffine
import Canon.QuantumGroup.Yangian.Poles
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The quantum loop operators of Gautam and Toledano Laredo

For a finite-dimensional module `V` over the Yangian whose currents have non-congruent poles the
loop generators act on the same space: `Ψ_i(z)` is the monodromy
`lim_N ∏_{|n| ≤ N} ξ_i(u + n)` of the difference equation `f(u + 1) = ξ_i(u) f(u)`, written in
`z = exp(2πiu)`, and `X^±_{i,k}` is `c_i^±` times the integral of `exp(2πiku) g_i^±(u) x^±_i(u)`
around the poles of `x^±_i(u)`, with `g_i^±(u)` the regularised product of the `ξ_i(u ± n)`,
`n ≥ 1`.  The operators are described by their matrix coefficients.

## Main definitions

* `QuantumGroup.Yangian.IsGTLAction C ħ c e`: for `ħ` not rational and a non-congruent `V`, an
  action of the quantum loop algebra on `W ≃ V` is given by these formulas with the constants `c`.
-/

noncomputable section

universe u v w

open Filter Topology

namespace QuantumGroup.Yangian

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

variable (V) in
/-- The product `ξ_i(u + e) ξ_i(u + 2e) ⋯ ξ_i(u + N e)`. -/
def shiftedProduct (i : I) (u e : ℂ) (N : ℕ) : Module.End ℂ V :=
  ((List.range N).map fun n : ℕ => xiField C ħ V i (u + e * (n + 1))).prod

variable (V) in
/-- The value at `u` of the rational function `x^±_i(u)` on `V`. -/
def xField (s : Bool) (i : I) (u : ℂ) : Module.End ℂ V :=
  ħ • RationalSeries.value (xOp C ħ V s i) u

/-- The coefficient at `φ` and `v` of `g_i^±(u) x^±_i(u)`, for a vector `v` with
`ξ_{i,0} v = d_i m v`: the limit of the products of the `ξ_i(u ± n)`, `1 ≤ n ≤ N`, regularised by
`exp(± a (γ - H_N))`, where `a = ħ d_i (m ± 2)` is `ħ` times the eigenvalue of `ξ_{i,0}` on
`x^±_i(u) v`, `H_N` is a harmonic number and `γ` is Euler's constant. -/
def gxCoeff (s : Bool) (i : I) (m : ℂ) (φ : Module.Dual ℂ V) (v : V) (u : ℂ) : ℂ :=
  limUnder atTop fun N : ℕ =>
    Complex.exp (sgn s * (ħ * C.d i * (m + 2 * sgn s)) *
        ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))) *
      φ (shiftedProduct C ħ V i u (sgn s) N (xField C ħ V s i u v))

/-- The coefficient at `φ` and `v` of the monodromy `lim_N ∏_{n = -N}^{N} ξ_i(u + n)`. -/
def monodromyCoeff (i : I) (φ : Module.Dual ℂ V) (v : V) (u : ℂ) : ℂ :=
  limUnder atTop fun N : ℕ =>
    φ ((shiftedProduct C ħ V i u 1 N * xiField C ħ V i u * shiftedProduct C ħ V i u (-1) N) v)

variable {W : Type w} [AddCommGroup W] [Module ℂ W] {q : ℂˣ} [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- The action of the quantum loop algebra at `q = exp(πiħ)` on `W`, moved to `V` by the
identification `e`, is **the action defined by Gautam and Toledano Laredo** from the Yangian
action on `V`, a non-congruent module (finite-dimensional), for `ħ` not rational, with the
constants `c s i`, for `c_i^±`, the sign being `+` for `true`: the constants satisfy
`c_i^+ c_i^- = d_i Γ(ħ d_i)²`; the series `Ψ^±_i(z)` are the expansions at `z = ∞` and at `z = 0`
of the monodromy of `ξ_i(u)`, where `z = exp(2πiu)`; and `X^±_{i,k}` is `c_i^±` times the sum over
the poles `p` of `x^±_i(u)` of the integral, divided by `2πi`, of `exp(2πiku) g_i^±(u) x^±_i(u)`
over a small circle around `p`; and `W` is a module over the `ℂ`-algebra, its scalars acting
through the algebra.  By `QuantumGroup.Yangian.isGTLAction_iff_shiftOp` this is the action by the
Borel transform of `log ξ_i(u)` and by `c_i^± ħ exp(2πikσ) g_i^±(σ) x^±_{i,0}`, for the shift `σ` of
the `x^±_{i,r}`.  Exactly one action of the quantum loop algebra on the space of `V` is given by
these formulas (`QuantumGroup.GTL.existsUnique_isGTLAction`).  For finite type other constants give
naturally isomorphic actions: `StatementNotions.MeromorphicTensor.exists_natural_isGTLAction`.

Convention: `c^{1/2}` acts as `1` and `φ^±_{i,±k}` is `Ψ^±_{i,±k}`; operators are fixed by their coefficients on the `ξ_{i,0}`-eigenvectors, which span as on every finite-dimensional module `ξ_{i,0}` is semisimple, the contour being small circles round the poles. 

On a joint eigenvector it exponentiates the zeros and poles of the eigenvalue:
`QuantumGroup.Yangian.IsGTLAction.h_smul_of_eigenvector`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.30
See more: gautam-toledano-laredo-yangians-quantum-loop p.31 -/
structure IsGTLAction (c : Bool → I → ℂ) (e : V ≃ₗ[ℂ] W) : Prop where
  /-- The parameter is not rational. -/
  irrational (r : ℚ) : ħ ≠ r
  /-- The module is non-congruent, in particular finite-dimensional. -/
  nonCongruent : IsNonCongruentModule C ħ V
  /-- The parameter of the quantum loop algebra. -/
  q_eq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)
  /-- The central element acts trivially. -/
  cHalf_smul (w : W) : QuantumAffine.cHalf C q 1 • w = w
  /-- The constants. -/
  const (i : I) : c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2
  /-- The raising and lowering operators. -/
  apply_x (s : Bool) (i : I) (k : ℤ) (m : ℂ) (v : V)
      (hv : xi C ħ i 0 • v = ((C.d i : ℂ) * m) • v) (φ : Module.Dual ℂ V) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      φ (e.symm (QuantumAffine.x C q (if s then 1 else -1) i k • e v)) = c s i *
        ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ V s i),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
            Complex.exp (2 * Real.pi * Complex.I * k * z) * gxCoeff C ħ s i m φ v z
  /-- The commuting operators. -/
  apply_phi (i : I) (v : V) (φ : Module.Dual ℂ V) : ∃ T : ℝ, ∀ u : ℂ,
    (u.im < -T → HasSum
      (fun k : ℕ => φ (e.symm (QuantumAffine.phi C q 1 i k • e v)) *
        (Complex.exp (2 * Real.pi * Complex.I * u))⁻¹ ^ k)
      (monodromyCoeff C ħ i φ v u)) ∧
    (T < u.im → HasSum
      (fun k : ℕ => φ (e.symm (QuantumAffine.phi C q (-1) i (-(k : ℤ)) • e v)) *
        Complex.exp (2 * Real.pi * Complex.I * u) ^ k)
      (monodromyCoeff C ħ i φ v u))
  /-- The scalars of the algebra act on `W` by its scalar multiplication. -/
  algebraMap_smul (a : ℂ) (w : W) : algebraMap ℂ (QuantumAffine C q) a • w = a • w

end QuantumGroup.Yangian

end
