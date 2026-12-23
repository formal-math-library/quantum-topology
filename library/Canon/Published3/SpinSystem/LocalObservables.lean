import Canon.Lemmas.Links3.Algebra.StarDirectLimit
import Canon.Lemmas.Links3.SpinSystem.Volume

/-!
# Local observables of a quantum spin system

Each site `x` of a set `V` has a quantum system with `d x` levels. The algebra of a finite set of
sites is the tensor product of the matrix algebras of its sites, and `A ↦ A ⊗ 1` includes it in the
algebra of every larger finite set. The local observables form the union of all these algebras. With
`n` levels at every natural number this is the infinite tensor power of the `n × n` matrices.

## Main definitions

* `Published3.LocalObservables d`: the algebra of local observables.
* `Published3.LocalObservables.of X`: the algebra of a finite set `X` of sites in it.
* `Published3.LocalObservables.supportedOn X`: the image of the latter.
* `Published3.LocalObservables.normalizedTrace`: the normalised trace.
* `Published3.TensorPower n`: the infinite tensor power of the `n × n` matrices.
-/

namespace Published3

open Quantum.Lattice SpinSystem

variable {V : Type*} [DecidableEq V]

/-- The algebra `𝒜_X` of a finite set `X` of sites: the operators on the tensor product of the
spaces of its sites. -/
abbrev LocalObservables.Volume (d : V → ℕ) (X : Finset V) : Type _ :=
  VolumeOp d X

/-- The algebra `𝒜_loc` of **local observables** of a quantum spin system with `d x` levels at the
site `x`: the union of the algebras `𝒜_X` of the finite sets `X` of sites, where `𝒜_X` is the tensor
product of the matrix algebras of the sites in `X` and lies in the algebra of every larger finite
set by `A ↦ A ⊗ 1`. It is the inductive limit of these algebras, without a completion.

See more: ogata-classification-pure-states p.4
See more: bmns-automorphic-equivalence-within p.11
See more: bmns-automorphic-equivalence-within p.24
Convention: the local spaces are finite-dimensional, given with bases, and `1 ≤ d x` in use; if `d x = 0` at some site the algebra is trivial. -/
def LocalObservables (d : V → ℕ) : Type _ :=
  DirectLimit (LocalObservables.Volume d) fun _ _ h => inclusion h

namespace LocalObservables

variable {d : V → ℕ}

section Algebra

set_option synthInstance.maxHeartbeats 200000

noncomputable instance : Ring (LocalObservables d) :=
  inferInstanceAs (Ring (DirectLimit (Volume d) fun _ _ h => inclusion h))

noncomputable instance : StarRing (LocalObservables d) :=
  inferInstanceAs (StarRing (DirectLimit (Volume d) fun _ _ h => inclusion h))

noncomputable instance : Algebra ℂ (LocalObservables d) :=
  inferInstanceAs (Algebra ℂ (DirectLimit (Volume d) fun _ _ h => inclusion h))

instance : StarModule ℂ (LocalObservables d) :=
  inferInstanceAs (StarModule ℂ (DirectLimit (Volume d) fun _ _ h => inclusion h))

end Algebra

/-- The embedding of the algebra of a finite set `X` of sites in the algebra of local observables:
an operator `A` of `X` goes to `A ⊗ 1`, with the identity at all sites outside `X`.

See more: ogata-classification-pure-states p.4
See more: bmns-automorphic-equivalence-within p.11
See more: bmns-automorphic-equivalence-within p.24
Convention: the embedding is injective where `1 ≤ d x` at every site, the source's case. -/
noncomputable def of (X : Finset V) : Volume d X →⋆ₐ[ℂ] LocalObservables d :=
  StarDirectLimit.of (A := Volume d) (fun _ _ h => inclusion h) X

/-- The star-subalgebra `𝒜_X` of the local observables of a finite set `X` of sites: the elements
`A ⊗ 1`, where `A` is an operator of `X` and the identity stands at all sites outside `X`.

See more: ogata-classification-pure-states p.4
Convention: sites of any set, with `1 ≤ d x` levels at the site `x`. -/
noncomputable def supportedOn (X : Finset V) : StarSubalgebra ℂ (LocalObservables d) :=
  (of X).range

/-- The **normalised trace** of the local observables: on the algebra of a finite set of sites it is
the trace of operators divided by the dimension of the space, so that the identity has trace `1`.

See more: banica-principles-operator-algebras p.276
Convention: the trace is defined on the union of the matrix algebras, before any completion. -/
noncomputable def normalizedTrace [∀ x, NeZero (d x)] : LocalObservables d →ₗ[ℂ] ℂ :=
  StarDirectLimit.liftLinear (A := Volume d) (fun _ _ h => inclusion h) (fun X => volumeTrace X)
    fun _ _ h x => volumeTrace_inclusion h x

end LocalObservables

/-- The **infinite tensor power** `⨂_{a ∈ ℕ} M_n(ℂ)` of the algebra of `n × n` matrices, without a
completion: the local observables of a spin system with `n` levels at each natural number. It is a
dense star-subalgebra of the uniformly hyperfinite algebra of type `n^∞`. -/
abbrev TensorPower (n : ℕ) : Type :=
  LocalObservables fun _ : ℕ => n

end Published3
