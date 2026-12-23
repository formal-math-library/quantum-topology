/-
The poles of the eigenvalues of the commuting currents of a Yangian module.
-/
import Canon.QuantumGroup.Yangian.Poles

/-!
# Poles of the eigenvalues

The operators `ξ_{i,r}` commute with each other, and on a finite-dimensional module the eigenvalues
of the series `ξ_i(u) = 1 + ħ ∑ r, ξ_{i,r} u^(-r-1)` are rational functions of `u`.  The functor of
Gautam and Toledano Laredo is fully faithful on the modules for which the poles of all these
eigenvalues lie in a suitable set.

## Main definitions

* `QuantumGroup.Yangian.eigenvaluePoles C ħ V`: the poles of the eigenvalues of all `ξ_i(u)`.
-/

noncomputable section

universe u v

namespace QuantumGroup.Yangian

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)
  (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

/-- The poles of the eigenvalues of the `ξ_i(u)` on `V`, over all nodes `i`: the rational functions
`γ(u) = 1 + ħ ∑ r, γ_r u^(-r-1)` for a node `i` and an eigenvector `v` with `ξ_{i,r} v = γ_r v` for
all `r`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.28
Convention: the page's set of poles of the eigenvalues of a commuting rational function `M`, here for `M = ξ_i(u)` and all nodes `i`. On a finite-dimensional module every eigenvalue of the commuting family `ξ_{i,r}` has an eigenvector, so this is every eigenvalue.
-/
def eigenvaluePoles : Set ℂ :=
  {z | ∃ (i : I) (γ : ℕ → ℂ) (v : V), v ≠ 0 ∧ (∀ r, xiOp C ħ V i r v = γ r • v) ∧
    z ∈ RationalSeries.poles (fun r => ħ * γ r)}

end QuantumGroup.Yangian

end
