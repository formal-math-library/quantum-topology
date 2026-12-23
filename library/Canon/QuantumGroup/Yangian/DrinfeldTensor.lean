/-
The deformed Drinfeld tensor product of two modules over a Yangian.
-/
import Canon.QuantumGroup.Yangian.Poles
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The deformed Drinfeld tensor product of Yangian modules

Drinfeld's coproduct of the Yangian, with the first factor shifted by a parameter `s`, acts on the
tensor product of two finite-dimensional modules `V`, `W` whenever the poles of `V` moved by `s`
avoid those of `W`.  It is group-like on the series `ξ_i(u)`; on `x^+_{i,r}` it adds to the primitive
term the residues at the poles of `W` of `v^r ξ_i(v - s) ⊗ x^+_i(v) / ħ`, and on `x^-_{i,r}` those at
the moved poles of `V` of `v^r x^-_i(v - s) ⊗ ξ_i(v) / ħ`.

## Main definitions

* `QuantumGroup.Yangian.IsDrinfeldTensor C ħ s e`: the module `U` is `V ⊗_s W` by `e`.
* `QuantumGroup.Yangian.IsTrivialModule C ħ V`: the trivial one-dimensional module.
-/

noncomputable section

universe u v w x

open Filter Topology TensorProduct

namespace QuantumGroup.Yangian

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)

/-- The operators of the shifted series `c(u - s)`, where `c(u) = ∑_r c_r u^(-r-1)`. -/
def shiftedOp {M : Type v} [AddCommGroup M] [Module ℂ M] (c : ℕ → M) (s : ℂ) (r : ℕ) : M :=
  ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * s ^ (r - k)) • c k

/-- A module over the Yangian is **trivial** if it is a line on which all the generators
`ξ_{i,r}` and `x^±_{i,r}` act as `0`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.20
See more: standard textbooks -/
def IsTrivialModule (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] : Prop :=
  Module.finrank ℂ V = 1 ∧
    ∀ (v : V) (i : I) (r : ℕ), xi C ħ i r • v = 0 ∧ ∀ s, x C ħ s i r • v = 0

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W]
  {U : Type x} [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]

/-- The module `U` is the **deformed Drinfeld tensor product** `V ⊗_s W`, by the identification `e`:
`V` and `W` are finite-dimensional, the poles of `V` moved by `s` are disjoint from those of `W`,
and the series `ξ_i(u)` act as `ξ_i(u - s) ⊗ ξ_i(u)`; `x^+_{i,r}` acts as the sum of
`τ_s x^+_{i,r} ⊗ 1` and `1/(2πiħ)` times the integral of `v^r ξ_i(v - s) ⊗ x^+_i(v)` around the poles
of `x^+_i` on `W`; and `x^-_{i,r}` as the sum of `1 ⊗ x^-_{i,r}` and `1/(2πiħ)` times the integral of
`v^r x^-_i(v - s) ⊗ ξ_i(v)` around the poles of `x^-_i` on `V`, moved by `s`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.19
Convention: finite-dimensional modules are the source's category for semisimple `g`; the poles of a module are those of all `ξ_i(u)^{±1}` and `x^±_i(u)` on it; the integrals are over small circles round the poles, given by matrix coefficients; `value` of the `x^±_{i,r}` is already `x^±_i(v)/ħ`. -/
structure IsDrinfeldTensor [IsScalarTower ℂ (Yangian C ħ) U] (s : ℂ) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) :
    Prop where
  /-- Both factors are finite-dimensional. -/
  finiteDimensional : FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W
  /-- The poles of `V` moved by `s` are none of the poles of `W`. -/
  disjoint_poleSet : Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W)
  /-- The series `ξ_i(u)` are group-like. -/
  xi_apply (i : I) (r : ℕ) (v : V) (w : W) :
    xi C ħ i r • e (v ⊗ₜ w) = e (shiftedOp (xiOp C ħ V i) s r v ⊗ₜ w + v ⊗ₜ (xi C ħ i r • w) +
      ħ • ∑ p ∈ Finset.range r, shiftedOp (xiOp C ħ V i) s p v ⊗ₜ (xi C ħ i (r - 1 - p) • w))
  /-- The raising operators. -/
  xPlus_apply (i : I) (r : ℕ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (x C ħ true i r • e (v ⊗ₜ w))) =
        φ (shiftedOp (xOp C ħ V true i) s r v) * ψ w +
          ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ W true i),
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
              z ^ r * φ (xiField C ħ V i (z - s) v) *
                ψ (RationalSeries.value (xOp C ħ W true i) z w)
  /-- The lowering operators. -/
  xMinus_apply (i : I) (r : ℕ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (x C ħ false i r • e (v ⊗ₜ w))) =
        φ v * ψ (x C ħ false i r • w) +
          ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ V false i),
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p + s, ε),
              z ^ r * φ (RationalSeries.value (xOp C ħ V false i) (z - s) v) *
                ψ (xiField C ħ W i z w)

end QuantumGroup.Yangian

end
