import Canon.Other.Proofs.QuantumGroup.Alcove

/-!
# Normalised simple Cartan data and the dual Coxeter number

A simple Lie algebra with its invariant form is recorded by a simple Cartan datum whose
symmetrisers give the short roots squared length two. The highest root of such a datum gives the
dual Coxeter number.

## Main definitions

* `Canon.CartanDatum.IsNormalisedSimple`
* `Canon.CartanDatum.IsHighestRoot`
* `Canon.CartanDatum.dualCoxeterNumber`
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The Cartan datum of a simple Lie algebra `g` together with its invariant form `(· | ·)`
normalised so that `(α | α) = 2` for every short root: the datum is simple and the form
`(α_i | α_j) = d i * a i j` takes the value two on the short roots.


-/
def IsNormalisedSimple : Prop :=
  D.IsSimple ∧ ∀ β, D.IsShortRoot β → D.form β β = 2

/-- The highest root: the positive root above every positive root in the coefficientwise order.


-/
def IsHighestRoot (θ : I →₀ ℤ) : Prop :=
  θ ∈ D.positiveRoots ∧ ∀ γ ∈ D.positiveRoots, γ ≤ θ

/-- The dual Coxeter number `⟨ρ, θ^∨⟩ + 1`, where `θ` is the highest root and
`θ^∨ = 2 θ / (θ | θ)`.


-/
def dualCoxeterNumber : ℕ :=
  sSup ((fun θ => (2 * D.weightPairing D.weylVector θ / D.form θ θ).toNat) ''
    {θ | D.IsHighestRoot θ}) + 1

end Canon.CartanDatum
