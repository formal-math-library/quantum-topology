/-
The sum of the constant terms of a splitting at a cusp and the expansion along classes modulo one.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound
import Canon.VolumeConjecture.Modularity.Proofs.SummandRoots

/-!
# A q-Pochhammer sum at a cusp

At the cusp `a / c` the summand at `exp (-2πi γ x)` is the summand at `exp (-2πi x)` times the
exponential of `splitExponent`, a function of the residue of the indices modulo `c` and of their
position in `[0, 1)`.  At a saddle the constant terms of these exponentials are a common non-zero
factor times the summands of `cuspTwist`, a sum of cyclic q-Pochhammer symbols over the residues.

## Main definitions

* `VolumeConjecture.ModularityAux.cuspTwist`: the sum over the residues, in any field.
* `VolumeConjecture.ModularityAux.OutOfRangeBelow`: the bound of the real value out of range.
* `VolumeConjecture.ModularityAux.HasCuspExpansion`: the expansion of a function of a rational
  number at every cusp.
-/

noncomputable section

open Finset Filter Asymptotics VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} (D : DilogData n)

/-- The product of `1 - w ζ ^ t` over `lo < t ≤ lo + r`, inverted where `r` is negative. -/
def twistProduct {R : Type*} [Field R] (ζ w : R) (lo r : ℤ) : R :=
  (∏ t ∈ range r.toNat, (1 - w * ζ ^ (lo + 1 + t))) /
    ∏ t ∈ range (-r).toNat, (1 - w * ζ ^ (lo - t))

/-- The exponent of `θ i` in a summand of `cuspTwist`. -/
def slopeExponent (σ : Fin n → ℤ) (i : Fin n) : ℤ :=
  ⌊∑ l, (D.quad i l + D.quad l i) * σ l⌋

/-- A summand of `cuspTwist`. -/
def twistSummand {R : Type*} [Field R] (ζ : R) (θ : Fin n → R) (σ : Fin n → ℤ) : R :=
  (-1) ^ signExponent D σ * ζ ^ powerExponent D σ * (∏ i, θ i ^ slopeExponent D σ i) *
    ∏ j, twistProduct ζ (∏ i, θ i ^ (D.term j).coeff i) (D.term j).offset
      (∑ i, (D.term j).coeff i * σ i) ^ (D.term j).sign

/-- The sum over the residues modulo `c` with `ζ ^ c = 1`; at a saddle `z` it is taken at
`ζ = exp (-2πi a / c)` and `θ i = exp (2πi z i / c)`. -/
def cuspTwist {R : Type*} [Field R] (c : ℕ) (ζ : R) (θ : Fin n → R) : R :=
  ∑ σ ∈ Fintype.piFinset fun _ : Fin n => range c, twistSummand D ζ θ fun i => (σ i : ℤ)

/-- Where some symbol leaves the open range the real value, which has period one in each
argument, is below `r`. -/
def OutOfRangeBelow (r : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
    (∃ j, (D.term j).realArg x ∉ Set.Ioo (0 : ℝ) 1) → D.realValue x < r

/-- The expansion at every cusp: along each class `ρ + n` the value at `γ (ρ + n)` is that at `ρ`
times `exp (r M / c) M^(3/2)` times one series in `M⁻¹`, `M = c (ρ + n) + e`, whose constant term is
not zero. -/
def HasCuspExpansion (J : ℚ → ℂ) (r : ℂ) : Prop :=
  ∀ (a b e : ℤ) (c : ℕ), 0 < c → a * e - b * c = 1 →
    ∃ κ : ℕ → ℂ, κ 0 ≠ 0 ∧ ∀ (ρ : ℚ) (m : ℕ),
      (fun k : ℕ => J ((a * (ρ + k) + b) / (c * (ρ + k) + e)) /
            (J ρ * Complex.exp (r * (((c * (ρ + k) + e : ℚ) : ℝ) : ℂ) / c) *
              ((((c * (ρ + k) + e : ℚ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
          ∑ i ∈ range m, κ i / (((c * (ρ + k) + e : ℚ) : ℝ) : ℂ) ^ i) =O[atTop]
        fun k : ℕ => ((((c * (ρ + k) + e : ℚ) : ℝ)) ^ m)⁻¹

end VolumeConjecture.ModularityAux

end
