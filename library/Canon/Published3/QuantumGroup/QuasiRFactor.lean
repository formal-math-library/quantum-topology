/-
The factor of the quasi-R-matrix of a quantum group that belongs to one root.
-/
import Canon.QuantumGroup.QExponential
import Canon.QuantumGroup.RootVector
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The factors of the quasi-R-matrix

The quasi-R-matrix of a quantum group `U` is a product of `q`-exponentials, one for each position
of a longest reduced word, that is for each positive root.  These are infinite sums of elements of
`U ⊗ U`.  They are formed in an algebra `A` with an algebra map `U ⊗ U → A` where they make sense:
a completion of `U ⊗ U`, or the endomorphisms of a tensor product of finite-dimensional modules.

## Main definition

* `Published3.QuantumGroup.quasiRFactor q C w r φ`: the factor for the position `r` of the word `w`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup
open scoped TensorProduct

/-- The **factor of the quasi-R-matrix** for the root `β` at the position `r` of a word `w`, in a
topological algebra `A` with an algebra map `φ : U ⊗ U → A`:

`exp_{q_β⁻²} ((q_β - q_β⁻¹) E_β ⊗ F_β) =
  ∑_n q_β^(n (n - 1) / 2) (q_β - q_β⁻¹)^n / [n]! E_β^n ⊗ F_β^n`.

Here `U` is the quantum group of the Cartan datum `C` over the field `k` at the unit `q`, `E_β` and
`F_β` are the root vectors, and `q_β = q ^ d_i` for the letter `i` of the word at the position `r`.
For a word with the single letter `i` this is the **rank-one quasi-R-matrix** of the simple root
`α_i`.

See more: lyubashenko-invariants-mcg p.22
See more: lyubashenko-invariants-mcg p.23
See more: lyubashenko-invariants-mcg p.22
Convention: the source's `A` is the completed tensor square of the `h`-adic quantum group; in any `A` the series is `QuantumGroup.qExponential`, a finite sum where `E_β ⊗ F_β` acts nilpotently. -/
def quasiRFactor {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)
    {A : Type*} [Ring A] [Algebra k A] [TopologicalSpace A] (w : List I) (r : Fin w.length)
    (φ : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] A) : A :=
  let p : kˣ := q ^ C.d (w.get r)
  qExponential (((p ^ 2)⁻¹ : kˣ) : k)
    (((p : k) - ((p⁻¹ : kˣ) : k)) •
      φ (Uq.posRootVector k q C w r ⊗ₜ[k] Uq.negRootVector k q C w r))

end Published3.QuantumGroup

end
