/-
The Kähler potentials on the slice that grow homogeneously.
-/
import Canon.SymplecticKhovanov.Slice
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Potentials on the slice

The contracting action on the slice `S_n` multiplies the entries of the `i`th block by `r ^ (2 i)`.
A Kähler form on `S_n` for which transport between the fibres can be rescaled comes from a potential
that is, far out, homogeneous for this action: a sum of powers of the moduli of the entries.  The
same functions of one variable serve for all `n`, as the slice `S_n` is a part of `S_{n+1}`.

## Main definitions

* `SymplecticKhovanov.slicePotential n φ`: the sum of functions `φ i` of the entries.
* `SymplecticKhovanov.IsSlicePotential n α φ`: it is a potential with the exponent `α`.
-/

open scoped ContDiff Laplacian

noncomputable section

namespace SymplecticKhovanov

/-- The function on the slice `S_n` that is the sum, over all entries of the blocks, of the function
`φ i` of an entry of block `i`.

See more: seidel-smith-link-invariant-symplectic p.36
Convention: blocks are numbered from `0`, so `φ i` is the source's `ψ_{2(i+1)}`; all four entries of the first block count, though its trace is zero. -/
def slicePotential (n : ℕ) (φ : ℕ → ℂ → ℝ) (y : Slice n) : ℝ :=
  ∑ p, φ p.1 (y.1 p)

/-- The functions `φ i`, for `i < n`, make an **asymptotically homogeneous potential**
`slicePotential n φ` on the slice `S_n`, with the exponent `α > n`: each is smooth, differs from the
power `|z| ^ (α / (i + 1))` by a function of compact support and has the positive area form
`-ddᶜφ_i`.  Such functions exist (`SymplecticKhovanov.exists_isSlicePotential`).  The potential is
proper, has a positive form `-ddᶜ`, and its critical points on the fibres over a compact set of
configurations are bounded (`SymplecticKhovanov.IsSlicePotential.exists_norm_le_fibreEquation`).

See more: seidel-smith-link-invariant-symplectic p.36 ; seidel-smith-link-invariant-symplectic p.37
Convention: the contracting action has the weight `2 (i + 1)` on block `i`, so the source's exponent `2 α / (2 (i + 1))` is `α / (i + 1)`; `-ddᶜφ` is the Laplacian of `φ` times the area form. -/
structure IsSlicePotential (n : ℕ) (α : ℝ) (φ : ℕ → ℂ → ℝ) : Prop where
  lt_exponent : n < α
  contDiff : ∀ i < n, ContDiff ℝ ∞ (φ i)
  hasCompactSupport : ∀ i < n, HasCompactSupport fun z => φ i z - ‖z‖ ^ (α / (i + 1))
  laplacian_pos : ∀ i < n, ∀ z, 0 < Δ (φ i) z

end SymplecticKhovanov
