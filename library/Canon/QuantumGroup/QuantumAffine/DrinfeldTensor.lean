/-
The deformed Drinfeld tensor product of two modules over a quantum loop algebra.
-/
import Canon.Analysis.RationalSeries
import Canon.QuantumGroup.QuantumAffine
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The deformed Drinfeld tensor product over the quantum loop algebra

Drinfeld's coproduct of the quantum loop algebra, with the first factor rotated by `ζ`, acts on
the tensor product of two finite-dimensional modules `V`, `W` whenever the poles of `V` times `ζ`
avoid those of `W`.

## Main definitions

* `QuantumGroup.QuantumAffine.IsDrinfeldTensor C q ζ e`: the module `U` is `V ⊗_ζ W` by `e`.
-/

noncomputable section

open Filter Topology TensorProduct
open scoped Pointwise

namespace QuantumGroup.QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The operator of `φ^s_{i,sn}` on `V`. -/
def phiOp (s : ℤˣ) (i : I) (n : ℕ) : Module.End ℂ V :=
  Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n))

/-- The operators `x^±_{i,r}`, `r ≥ 0`, on `V`: the coefficients of `X^±_i(z) / z` at infinity. -/
def xModeOp (s : ℤˣ) (i : I) (r : ℕ) : Module.End ℂ V :=
  Algebra.lsmul ℂ ℂ V (x C q s i r)

/-- The set `σ(V)` of the poles of the rational functions `Ψ_i(z)^{±1}` and `X^±_i(z)` on `V`, over
all nodes `i`, from their expansions at `∞`: the expansion of `Ψ_i(z)` there is the series of the
`φ^+_{i,n}` in `z⁻¹`, invertible as `φ^+_{i,0}` is, and that of `X^±_i(z)/z` is the series of the
`x^±_{i,r}`, `r ≥ 0`; on finite-dimensional modules with `c^{1/2} = 1` the point `0` is no pole. -/
def poleSet : Set ℂ :=
  ⋃ i, RationalSeries.poles (fun n => phiOp C q V 1 i (n + 1)) ∪
    RationalSeries.poles (fun n =>
      PowerSeries.coeff (n + 1) (Ring.inverse (PowerSeries.mk (phiOp C q V 1 i)))) ∪
    ⋃ s, RationalSeries.poles (xModeOp C q V s i)

/-- The value at `z` of the rational function `Ψ_i(z)` on `V`, from its expansion at infinity. -/
def psiField (i : I) (z : ℂ) : Module.End ℂ V :=
  phiOp C q V 1 i 0 + RationalSeries.value (fun n => phiOp C q V 1 i (n + 1)) z

variable {V}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (QuantumAffine C q) U]

/-- The module `U` is the **deformed Drinfeld tensor product** `V ⊗_ζ W`, by the identification `e`:
`φ^±_{i,±m}` acts as `∑_{p + p' = m} ζ^(±p) φ^±_{i,±p} ⊗ φ^±_{i,±p'}`; `x^+_{i,k}` as the sum of
`ζ^k x^+_{i,k} ⊗ 1` and `1/2πi` times the integral of `w^(k-1) Ψ_i(w/ζ) ⊗ X^+_i(w)` around the poles
of `X^+_i` on `W`; and `x^-_{i,k}` as the sum of `1 ⊗ x^-_{i,k}` and `1/2πi` times the integral of
`w^(k-1) X^-_i(w/ζ) ⊗ Ψ_i(w)` around the poles of `X^-_i` on `V`, times `ζ`.  Here `V` and `W`
are finite-dimensional, `c^{1/2}` acts as `1` on them and on `U`, and the poles of `V` times `ζ` are
disjoint from those of `W`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.17
Convention: `c^{1/2} = 1`, as the source's quantum loop algebra modules appear here; the source's `g` is semisimple (`C` of finite type), for other `C` the same conditions are asked; integrals are over small circles round the poles, via matrix coefficients; `X^±_i(w)/w` is expanded at `∞`. -/
structure IsDrinfeldTensor [IsScalarTower ℂ (QuantumAffine C q) U]
    (ζ : ℂˣ) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) : Prop where
  /-- Both factors are finite-dimensional. -/
  finiteDimensional : FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W
  /-- The central element acts trivially on the factors. -/
  cHalf_smul_factors : (∀ v : V, cHalf C q 1 • v = v) ∧ ∀ w : W, cHalf C q 1 • w = w
  /-- The poles of `V` times `ζ` are none of the poles of `W`. -/
  disjoint_poleSet : Disjoint ((ζ : ℂ) • poleSet C q V) (poleSet C q W)
  /-- The central element acts trivially. -/
  cHalf_smul (u : U) : cHalf C q 1 • u = u
  /-- The series `Ψ_i(z)` are group-like. -/
  phi_apply (s : ℤˣ) (i : I) (m : ℕ) (v : V) (w : W) :
    phi C q s i ((s : ℤ) * m) • e (v ⊗ₜ w) = e (∑ p ∈ Finset.range (m + 1),
      (ζ : ℂ) ^ ((s : ℤ) * p) • (phiOp C q V s i p v ⊗ₜ phiOp C q W s i (m - p) w))
  /-- The raising operators. -/
  xPlus_apply (i : I) (k : ℤ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (x C q 1 i k • e (v ⊗ₜ w))) =
        (ζ : ℂ) ^ k * φ (x C q 1 i k • v) * ψ w +
          ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q W 1 i),
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
              z ^ k * φ (psiField C q V i (z / ζ) v) *
                ψ (RationalSeries.value (xModeOp C q W 1 i) z w)
  /-- The lowering operators. -/
  xMinus_apply (i : I) (k : ℤ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (x C q (-1) i k • e (v ⊗ₜ w))) =
        φ v * ψ (x C q (-1) i k • w) +
          ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q V (-1) i),
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(ζ * p, ε),
              z ^ k * (ζ : ℂ)⁻¹ * φ (RationalSeries.value (xModeOp C q V (-1) i) (z / ζ) v) *
                ψ (psiField C q W i z w)

end QuantumGroup.QuantumAffine

end
