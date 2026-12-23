/-
The grading of a quantum group by the lattice of its torus part.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Canon.QuantumGroup.Basic

/-!
# The grading of `U_q(𝔤)` by the lattice of its torus part

The quantized enveloping algebra `U_q(𝔤)` with torus part indexed by a group `Λ` is graded by
`Λ`: the generators `E i`, `F i`, `K μ` have the degrees `α_i`, `-α_i`, `0`, where
`α_i = R.root i` is the `i`-th simple root.  For the root lattice this is the grading of
`U_q(𝔤)` by the root lattice.

## Main definitions

* `QuantumGroup.Uq.gradedPart k q R μ`: the part of degree `μ` of `U_q(𝔤)`, spanned by the
  products of generators whose degrees add up to `μ`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The generator of `U_q(𝔤)` attached to a symbol: `E i` for a symbol of the first kind,
`F i` for a symbol of the second kind, `K μ` for a symbol of the third kind. -/
noncomputable def generator : I ⊕ I ⊕ Λ → Uq k q R :=
  Sum.elim (E k q R) (Sum.elim (F k q R) (K k q R))

/-- The degree of a symbol: `α_i` for `E i`, `-α_i` for `F i` and `0` for `K μ`, where
`α_i = R.root i`. -/
def symbolDegree : I ⊕ I ⊕ Λ → Λ :=
  Sum.elim R.root (Sum.elim (fun i => -R.root i) fun _ => 0)

/-- The part of degree `μ` of `U_q(𝔤)` for its grading by the group `Λ` of the torus part, in
which `E i` has degree `α_i = R.root i`, `F i` has degree `-α_i` and `K ν` has degree `0`: the
span of the products of generators whose degrees add up to `μ`.  An element of this part is
homogeneous of degree `μ`.

See more: garoufalidis-le-q-holonomic p.25
Convention: the degrees lie in the group `Λ` of the root datum; the source's grading by the root lattice is the case of the root lattice datum. -/
noncomputable def gradedPart (μ : Λ) : Submodule k (Uq k q R) :=
  Submodule.span k {x | ∃ l : List (I ⊕ I ⊕ Λ),
    (l.map (symbolDegree R)).sum = μ ∧ x = (l.map (generator k q R)).prod}

end Uq

end QuantumGroup
