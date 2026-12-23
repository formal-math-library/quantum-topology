/-
The telescopic decomposition of the time average of an observable of a quantum lattice system.
-/
import Canon.Published.Lattice.TraceOut

/-!
# The telescopic decomposition of the time average of an observable

Let `a` be an observable of a finite set `X` of sites of a quantum lattice system whose sites form a
metric space, and let `X_n` be the set of the sites at distance at most `n` from `X`. The evolution
by the Hamiltonian of a finite volume `Λ` carries `a` to observables `τ_t(a)` of larger and larger
sets of sites. The average of these over the time `t`, with a weight, is a sum of terms that are
observables of the sets `X_n`. They are the differences of its approximations by observables of
these sets, which are obtained by the normalised trace over the sites of `Λ` outside `X_n`.

* `Published.Lattice.farSites`: the sites of `Λ` outside `X_n`.
* `Published.Lattice.telescopicPiece`: the terms of the decomposition.
-/

namespace Published.Lattice

open Quantum Quantum.Lattice

variable {V : Type*} [MetricSpace V] [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

open Classical in
/-- The sites of the finite volume `Λ` whose distance from every site of `X` is more than `n`. -/
noncomputable def farSites (Λ X : Finset V) (n : ℕ) : Finset V :=
  {z ∈ Λ | ∀ x ∈ X, n < dist z x}

/-- The *telescopic decomposition* around a set `X` of sites of the weighted time average of an
observable `a`, which evolves by the Hamiltonian `H` of the finite volume `Λ`: the term of index `0`
is `∫ Π_X (τ_t(a)) W(t) dt`, and the term of index `n ≥ 1` is
`∫ Π_{X_n} (τ_t(a)) W(t) dt - ∫ Π_{X_{n-1}} (τ_t(a)) W(t) dt`.  Here `τ_t(a)` is
`exp (i t H) a exp (-i t H)`, `X_n` is the set of the sites at distance at most `n` from `X`, and
`Π_Z` is the normalised trace over the sites of `Λ` outside `Z`.

See more: bmns-automorphic-equivalence-within p.18; bmns-automorphic-equivalence-within p.24
Convention: `Π_Z` is applied to the integral `∫ τ_t(a) W(t) dt`, which is the same, being linear and continuous; `a` may be any observable, in the source it is one of `X`, and `W` any function, in the source `W_γ`; of the product states that may define `Π_Z` it is the trace; `X_0 = X`. -/
noncomputable def telescopicPiece (hι : IsQuasiLocalAlgebra d ι) (W : ℝ → ℝ) {Λ : Finset V}
    (H : VolumeOp d Λ) (X : Finset V) (a : A) : ℕ → A
  | 0 => traceOut hι (farSites Λ X 0) (SpectralFlow.generator W (ι Λ H) a)
  | n + 1 => traceOut hι (farSites Λ X (n + 1)) (SpectralFlow.generator W (ι Λ H) a) -
      traceOut hι (farSites Λ X n) (SpectralFlow.generator W (ι Λ H) a)

end Published.Lattice
