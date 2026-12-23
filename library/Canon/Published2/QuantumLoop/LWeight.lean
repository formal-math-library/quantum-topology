/-
ℓ-weight spaces and singular vectors of modules over quantum affine algebras.
-/
import Canon.QuantumGroup.QuantumAffine
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# ℓ-weight spaces and singular vectors

## Main definitions

* `Published2.QuantumLoop.lWeightSpace C q V γ`: the joint generalised eigenspace of the operators
  `φ^±_{i,±n}` for a family `γ` of eigenvalues.
* `Published2.QuantumLoop.singularVectors C q V`: the vectors that all `x^+_{i,r}` kill.
-/

noncomputable section

namespace Published2.QuantumLoop

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (V : Type*) [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The **ℓ-weight space** of a family `γ` of complex numbers in a module over a quantum affine
algebra: the vectors `v` with a power `p`, the same for all operators, such that
`(φ^±_{i,±n} - γ^±_{i,±n})^p v = 0` for every node `i` and every `n ≥ 0`.

See more: frenkel-mukhin-combinatorics-q-characters p.10
Convention: `γ s i n` belongs to `φ^s_{i,sn}`; the `φ^±_{i,n}` with `±n < 0` are `0` and are left out. The module is arbitrary (source: finite-dimensional). -/
def lWeightSpace (γ : ℤˣ → I → ℕ → ℂ) : Submodule ℂ V :=
  ⨆ p : ℕ, ⨅ (s : ℤˣ) (i : I) (n : ℕ), Module.End.genEigenspace
    (Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n))) (γ s i n) p

/-- The **singular vectors** of a module over a quantum affine algebra: the vectors that every
`x^+_{i,r}` kills.  A highest ℓ-weight vector is a nonzero singular vector that is an eigenvector of
all `φ^±_{i,n}` and is fixed by the central `c^{1/2}`.

See more: standard textbooks -/
def singularVectors : Submodule ℂ V :=
  ⨅ (i : I) (r : ℤ), LinearMap.ker (Algebra.lsmul ℂ ℂ V (x C q 1 i r))

end Published2.QuantumLoop
