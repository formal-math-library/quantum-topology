/-
Poles of the currents of a Yangian module, and non-congruent sets.
-/
import Canon.Analysis.RationalSeries
import Canon.QuantumGroup.Yangian
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Poles of the currents of a Yangian module

On a finite-dimensional module `V` over the Yangian the series
`ξ_i(u) = 1 + ħ ∑ r, ξ_{i,r} u^(-r-1)` and `x^±_i(u) = ħ ∑ r, x^±_{i,r} u^(-r-1)` are expansions
at infinity of rational functions with values in `End V`.  Their expansions less the constant
terms are the sequences of operators `ħ ξ_{i,r}` and `ħ x^±_{i,r}`.

## Main definitions

* `Complex.AreNonCongruent A B`: no element of `A` differs from one of `B` by a nonzero integer.
* `Complex.IsNonCongruent A`: no two elements of `A` differ by a nonzero integer.
* `QuantumGroup.Yangian.xiPoles C ħ V i`: the poles of `ξ_i(u)` for one node.
* `QuantumGroup.Yangian.xPoles C ħ V s i`: the poles of `x^±_i(u)` for one node.
* `QuantumGroup.Yangian.poleSet C ħ V`: the poles of all `ξ_i(u)^{±1}` and `x^±_i(u)` on `V`.
* `QuantumGroup.Yangian.IsNonCongruentModule C ħ V`: the poles of each `x^±_i(u)` on the
  finite-dimensional module `V` are non-congruent.
* `QuantumGroup.Yangian.eigenvalueZerosPoles C ħ V`: the zeros and poles of the eigenvalues.
* `QuantumGroup.Yangian.weightSpace C ħ V μ`: the weight space of a weight `μ`.
-/

noncomputable section

universe u v

namespace Complex

/-- Two sets `A`, `B` of complex numbers are **non-congruent** if no element of `A` differs from
an element of `B` by a nonzero integer.

See more: gautam-toledano-laredo-yangians-quantum-loop p.27 -/
def AreNonCongruent (A B : Set ℂ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ n : ℤ, a - b = n → n = 0

/-- A set of complex numbers is called **non-congruent** when it is non-congruent to itself: no two of its
elements differ by a nonzero integer.

See more: gautam-toledano-laredo-yangians-quantum-loop p.27 -/
def IsNonCongruent (A : Set ℂ) : Prop :=
  AreNonCongruent A A

end Complex

namespace QuantumGroup.Yangian

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)
  (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

/-- The operators `ξ_{i,r}` on `V`, for `r = 0, 1, …`. -/
def xiOp (i : I) (r : ℕ) : Module.End ℂ V :=
  Algebra.lsmul ℂ ℂ V (xi C ħ i r)

/-- The operators `x^±_{i,r}` on `V`, for `r = 0, 1, …`, the sign being `+` for `true`. -/
def xOp (s : Bool) (i : I) (r : ℕ) : Module.End ℂ V :=
  Algebra.lsmul ℂ ℂ V (x C ħ s i r)

/-- The coefficients `η_r` of the inverse series `ξ_i(u)⁻¹ = 1 + ħ ∑ r, η_r u^(-r-1)`, scaled by
`ħ`: the operators `ħ η_r`. -/
def xiInvOp (i : I) (r : ℕ) : Module.End ℂ V :=
  PowerSeries.coeff (r + 1) (PowerSeries.invOfUnit
    (PowerSeries.mk fun n => if n = 0 then 1 else ħ • xiOp C ħ V i (n - 1)) 1)

/-- The poles of the rational function `ξ_i(u)` on `V`, for one node `i`: those of the expansion
`ħ ∑ r, ξ_{i,r} u^(-r-1)`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.4
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.31
Convention: on a finite-dimensional module they contain the poles of `x^±_i(u)`, the poles by which the source's p.31 defines non-congruence; for a series that is not rational every number counts as a pole. -/
def xiPoles (i : I) : Set ℂ :=
  RationalSeries.poles (fun r => ħ • xiOp C ħ V i r)

/-- The poles of the rational function `x^±_i(u)` on `V`, for one node `i`, the sign being `+` for
`true`: those of the expansion `ħ ∑ r, x^±_{i,r} u^(-r-1)`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.30
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.31
Convention: these are the poles by which the sources define non-congruence; for semisimple `𝔤`, the case meant, the sources' modules are the finite-dimensional ones, on which the series is rational; for a series that is not rational every number counts as a pole. -/
def xPoles (s : Bool) (i : I) : Set ℂ :=
  RationalSeries.poles (fun r => ħ • xOp C ħ V s i r)

/-- The set `σ(V)` of the poles of the rational functions `ξ_i(u)^{±1}` and `x^±_i(u)` on `V`,
over all nodes `i`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.19
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.16
Convention: for semisimple `𝔤`, the case meant, the sources' modules are the finite-dimensional ones, on which the series are rational; for a module on which the series are not rational every number counts as a pole. -/
def poleSet : Set ℂ :=
  ⋃ i, xiPoles C ħ V i ∪ RationalSeries.poles (xiInvOp C ħ V i) ∪ ⋃ s, xPoles C ħ V s i

/-- A module over the Yangian is **non-congruent** if it is finite-dimensional and, for each node
`i`, no two poles of `x^+_i(u)` differ by a nonzero integer, nor two poles of `x^-_i(u)`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.30
See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.31
Convention: for semisimple `𝔤`, the case meant, the sources' modules, the integrable ones in category `𝒪`, are the finite-dimensional ones. -/
def IsNonCongruentModule : Prop :=
  FiniteDimensional ℂ V ∧ ∀ s i, Complex.IsNonCongruent (xPoles C ħ V s i)

/-- The zeros and poles of the eigenvalues of the `ξ_i(u)` on `V`: the rational functions
`γ(u) = 1 + ħ ∑ r, γ_r u^(-r-1)` of a node `i` and an eigenvector `v` with `ξ_{i,r} v = γ_r v`
for all `r`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.20
Convention: on a finite-dimensional module every eigenvalue of the commuting family `ξ_{i,r}` has an eigenvector, so this is every eigenvalue. -/
def eigenvalueZerosPoles : Set ℂ :=
  {z | ∃ (i : I) (γ : ℕ → ℂ) (v : V), v ≠ 0 ∧ (∀ r, xiOp C ħ V i r v = γ r • v) ∧
    (z ∈ RationalSeries.poles (fun r => ħ * γ r) ∨ 1 + ħ * RationalSeries.value γ z = 0)}

/-- The weight space `V_μ` of a Yangian module: the vectors on which every `ξ_{i,0}` acts as
`d_i μ_i`, for a weight `μ ∈ 𝔥^*` given by its values `μ_i = ⟨μ, α_i^∨⟩` on the simple coroots.

See more: gautam-toledano-laredo-yangians-quantum-loop p.16
Convention: a weight is the vector of its complex values on the simple coroots, a basis of the Cartan subalgebra, and `ξ_{i,0}` acts as `d_i α_i^∨`. -/
def weightSpace (μ : I → ℂ) : Submodule ℂ V :=
  ⨅ i, LinearMap.ker (xiOp C ħ V i 0 - ((C.d i : ℂ) * μ i) • LinearMap.id)

/-- The value at `u` of the rational function `ξ_i(u)` on `V`. -/
def xiField (i : I) (u : ℂ) : Module.End ℂ V :=
  1 + ħ • RationalSeries.value (xiOp C ħ V i) u

end QuantumGroup.Yangian

end
