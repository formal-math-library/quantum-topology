/-
The Hopf link and the chains of unknots, coloured by weights of a quantum group at a root of unity.
-/
import Canon.ColoredJones.RossoJones
import Canon.Published.QuantumGroup.SMatrixNumerator
import Canon.RootSystem.Alcove
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Hopf link and chains of unknots coloured by weights

Let `q` be a root of unity in a field `K`, with `q ^ 2` of order `ℓ`.  The weights of the alcove
of `ℓ` label the simple objects of the modular category of a quantum group at `q`.  This file
gives the values of this category at the Hopf link with two colours and at a chain of unknots with
framings, the link of the surgery that makes a lens space.

The form on the weights has its values in the multiples of `1 / D`, where `D` is the index of the
root lattice in the weight lattice.  So the datum is a `D`-th root `s` of `q`, not `q` alone.

## Main definitions

* `Published.QuantumGroup.hopfLinkValue`: the Hopf link coloured by two weights.
* `Published.QuantumGroup.chainLinkValue`: a chain of unknots with framings.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K] (s : Kˣ)

/-- The value of the Hopf link with its two components coloured by the weights `x` and `y`, for
the quantum group of the Cartan datum `C` at the root of unity `q = s ^ D`.  It is the sum
`∑ w, sgn(w) q ^ (2 (x + ρ, w (y + ρ)))` over the Weyl group, divided by the same sum for
`x = y = 0`: the entry `S_{x y}` of the modular `S`-matrix, divided by `S_{0 0}`.

See more: rowell-quantum-groups-unitary p.6
Convention: `s` is a `D`-th root of the `q` of the source, `D` the determinant of the Cartan matrix, and the form has short roots of square length `2`; for `SU(n)` at level `k` one takes `s = exp(π i / (n (k + n)))`; the value is defined for all weights, and is `0` if the sum for `x = y = 0` is `0`. -/
noncomputable def hopfLinkValue (x y : I → ℤ) : K :=
  sMatrixNumerator C s (x + C.rho) (y + C.rho) / sMatrixNumerator C s C.rho C.rho

/-- The value of a chain of `n + 1` unknots, each linked once with the next, for the quantum group
of the Cartan datum `C` at the root of unity `q = s ^ D`.  The first unknot has the framing `0`
and the colour `x`.  The others have the framings `a₁, …, aₙ` of the given list, and the value is
the sum over all their colours `y₁, …, yₙ` in the alcove, weighted by the quantum dimensions of
the colours: `∑ S_{x y₁} θ_{y₁} ^ a₁ S_{y₁ y₂} ⋯ θ_{yₙ} ^ aₙ S_{yₙ 0}`, where `S` is the value of
the Hopf link and `θ` the twist scalar.  For `x = 0` it is the sum that gives, up to a
normalisation, the invariant of the lens space made by surgery on the chain with the framings
`a₁, …, aₙ`.

See more: bdsv-modular-categories-bordism p.54
See more: lyubashenko-invariants-mcg p.58
Original citation: Jeffrey, Chern–Simons–Witten invariants of lens spaces and torus bundles, and the semiclassical approximation.
See more: standard notion (Hansen, Takata, Reshetikhin–Turaev invariants of Seifert 3-manifolds for classical
simple Lie algebras, and their asymptotic expansions, arXiv:math/0209403, §4, definition of G^C and
Corollary 4.2 (after Jeffrey, 1992))
Convention: the modular category is that of the quantum group at `q`, whose simple objects are labelled by the weights of the alcove of the order of `q ^ 2`; the value is that of the link, without the power of `p` of the source; `s` is a `D`-th root of `q`, `D` the determinant of the Cartan matrix. -/
noncomputable def chainLinkValue : List ℤ → (I → ℤ) → K
  | [], x => hopfLinkValue C s x 0
  | a :: l, x => ∑ᶠ y ∈ C.alcove (orderOf (s ^ (2 * C.index))),
      hopfLinkValue C s x y * ((C.twistScalar s y ^ a : Kˣ) : K) * chainLinkValue l y

end Published.QuantumGroup
