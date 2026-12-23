import Canon.Other.Proofs.QuantumGroup.WeylGroup
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Order.Lattice.Nat

/-!
# Coxeter number, lacing number and fundamental alcove

Numerical invariants of a Cartan datum that govern representation theory at roots of unity, and the
alcove of weights `λ` with `λ + ρ` between the origin and the first wall.

Weights are written in fundamental coordinates, `I → ℤ`, as in `CartanDatum.weightLattice`.
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The pairing `(λ | β)` of a weight, given by its values on the simple coroots, with an element
of the root lattice, for the invariant form `(α_i | α_j) = d i * a i j` of the datum; on simple
roots it is `(λ | α_i) = d i * λ i`. Multiplying the symmetrisers by a factor multiplies it by the
same factor. -/
def weightPairing (μ : I → ℤ) : (I →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun i => (D.d i : ℤ) * μ i

@[simp] lemma weightPairing_single (μ : I → ℤ) (i : I) (n : ℤ) :
    D.weightPairing μ (single i n) = n * ((D.d i : ℤ) * μ i) := by
  simp [weightPairing, linearCombination_single]

/-- A short root: a root, of either sign, whose squared length is at most that of every root.


-/
def IsShortRoot (β : I →₀ ℤ) : Prop :=
  (β ∈ D.positiveRoots ∨ -β ∈ D.positiveRoots) ∧ ∀ γ ∈ D.positiveRoots, D.form β β ≤ D.form γ γ

/-- The highest short root: the short root above every short root in the coefficientwise order.


-/
def IsHighestShortRoot (β : I →₀ ℤ) : Prop :=
  D.IsShortRoot β ∧ ∀ γ, D.IsShortRoot γ → γ ≤ β

/-- The Coxeter number, one more than the largest height of a positive root.



-/
def coxeterNumber : ℕ :=
  sSup ((fun β : I →₀ ℤ => (β.sum fun _ c => c).toNat) '' D.positiveRoots) + 1

/-- The lacing number: the largest absolute value of an off-diagonal Cartan entry, and `1` when
all of these vanish. It is the ratio of squared lengths of long and short roots of a simple datum.



-/
def lacingNumber : ℕ :=
  sSup (insert 1 {n | ∃ i j, i ≠ j ∧ (D.a i j).natAbs = n})

/-- The root whose hyperplane bounds the fundamental alcove at level `ℓ` from above: the highest
root when the lacing number divides `ℓ`, the highest short root otherwise. -/
def IsAlcoveWallRoot (ℓ : ℕ) (θ : I →₀ ℤ) : Prop :=
  if D.lacingNumber ∣ ℓ then θ ∈ D.positiveRoots ∧ ∀ γ ∈ D.positiveRoots, γ ≤ θ
  else D.IsHighestShortRoot θ

/-- The fundamental alcove at level `ℓ`: weights `λ` with `⟨λ + ρ, α_i^∨⟩ > 0` for every simple
root and `⟨λ + ρ, θ₀⟩ < ℓ`, in the form giving short roots squared length two, for the wall root
`θ₀`: the highest root if the lacing number divides `ℓ` and the highest short root otherwise.


-/
def fundamentalAlcove (ℓ : ℕ) : Set (I → ℤ) :=
  {μ | (∀ i, 0 < (μ + D.weylVector) i) ∧
    ∀ φ θ, D.IsHighestShortRoot φ → D.IsAlcoveWallRoot ℓ θ →
      2 * D.weightPairing (μ + D.weylVector) θ < ℓ * D.form φ φ}

end Canon.CartanDatum
