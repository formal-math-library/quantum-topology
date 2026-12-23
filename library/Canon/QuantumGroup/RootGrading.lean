/-
The gradings of the quantized enveloping algebras `U_h(𝔤)` and `U_q(𝔤)` by the root lattice.
-/
import Canon.Hadic.Convergent
import Canon.QuantumGroup.Grading
import Canon.QuantumGroup.RootLattice
import Canon.QuantumGroup.Uh

/-!
# The gradings of `U_h(𝔤)` and `U_q(𝔤)` by the root lattice

The root lattice `Y` of a Cartan datum on `I` is the free abelian group `I →₀ ℤ` on the simple
roots `α_i = Finsupp.single i 1`.  Both the `h`-adic quantized enveloping algebra `U_h(𝔤)` and
the quantum group `U_q(𝔤)` are graded by `Y`, the generators `E_i`, `F_i` having the degrees
`α_i`, `-α_i` and the Cartan generators `H_i`, `K_γ` the degree `0`.

## Main definitions

* `QuantumGroup.rootGrading k C t L q`: the two gradings, as the triple of the family of the
  parts of `U_h(𝔤)`, the elements of a given degree of a subset of `U_h(𝔤)`, and the family of
  the parts of `U_q(𝔤)`.
* `QuantumGroup.UhB.gradedPart k C t μ`: the elements of degree `μ` of `U_h(𝔤)`, the closure in
  the `h`-adic topology of the span of the products of generators whose degrees add up to `μ`.
* `QuantumGroup.UhB.homogeneousPart k C t A μ`: the elements of degree `μ` of a subset `A` of
  `U_h(𝔤)`.
-/

namespace QuantumGroup

open PowerSeries

variable {I : Type*}

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The topological generator of `U_h(𝔤)` attached to a symbol: `E i` for a symbol of the first
kind, `F i` for a symbol of the second kind, `H i` for a symbol of the third kind. -/
noncomputable def generator : I ⊕ I ⊕ I → UhB k C t :=
  Sum.elim (E k C t) (Sum.elim (F k C t) (H k C t))

/-- The degree of a symbol in the root lattice `I →₀ ℤ`: the simple root `α_i`, the `i`-th basis
vector, for `E i`; its opposite `-α_i` for `F i`; and `0` for `H i`. -/
noncomputable def symbolDegree : I ⊕ I ⊕ I → I →₀ ℤ :=
  Sum.elim (fun i => Finsupp.single i 1) (Sum.elim (fun i => -Finsupp.single i 1) fun _ => 0)

/-- The part of degree `μ` of `U_h(𝔤)` for its grading by the root lattice `Y = I →₀ ℤ`, in
which `E i` has the degree `α_i`, `F i` the degree `-α_i` and `H i` the degree `0`: the closure,
in the `h`-adic topology, of the span of the products of the generators `E i`, `F i`, `H i`
whose degrees add up to `μ`.  The closure is taken because `U_h(𝔤)` is generated
topologically: the series `K_i = e^{d_i t h H_i}` in the `H i` is an element of degree `0`. -/
noncomputable def gradedPart (μ : I →₀ ℤ) : Submodule k⟦X⟧ (UhB k C t) :=
  Hadic.closure k (Submodule.span k⟦X⟧ {x | ∃ l : List (I ⊕ I ⊕ I),
    (l.map symbolDegree).sum = μ ∧ x = (l.map (generator k C t)).prod})

/-- The elements of degree `μ` of a subset `A` of `U_h(𝔤)`, for the grading of `U_h(𝔤)` by the
root lattice. -/
def homogeneousPart (A : Set (UhB k C t)) (μ : I →₀ ℤ) : Set (UhB k C t) :=
  A ∩ gradedPart k C t μ

end UhB

/-- The gradings by the root lattice `Y = I →₀ ℤ` of the `h`-adic quantized enveloping algebra
`U_h(𝔤)` and of the quantum group `U_q(𝔤)` with generators `E i`, `F i` and `K γ`, `γ` in `Y`:
the generators `E i` and `F i` have the degrees `α_i` and `-α_i`, and the Cartan generators
`H i` of `U_h(𝔤)` and `K γ` of `U_q(𝔤)` have the degree `0`.  The two gradings are given as
a triple:

* the family of the parts of `U_h(𝔤)`, where the part of degree `μ` is the closure, in the
  `h`-adic topology, of the span of the products of the generators `E i`, `F i`, `H i` whose
  degrees add up to `μ`;
* the function that sends a subset `A` of `U_h(𝔤)` and a degree `μ` to the set of the elements
  of degree `μ` of `A`, the source's `A_μ`;
* the family of the parts of `U_q(𝔤)`, where the part of degree `μ` is the span of the products
  of the generators `E i`, `F i`, `K γ` whose degrees add up to `μ`.

An element `x` of the part of degree `μ` is homogeneous of degree `μ`, written `|x| = μ` in
the source.

See more: habiro-le-unified-simple-lie p.38
See more: habiro-le-unified-simple-lie p.38
Convention: the root lattice is the free abelian group on the index set, with the simple roots as basis; the Cartan generators `H i` of `U_h(𝔤)` are the coroots, of which the source's `H_α` are the multiples `d_i • H i`, with the same closed span of products; `t = 1/2` gives the source's `U_h`, and every Cartan datum and every `t` are allowed; the source's field `ℂ(v)` and its `v` are any field `L` and any unit `q` of `L`, and its `K_α^{±1}`, `α` simple, are the `K (±α_i)`, which generate the `K γ`. -/
noncomputable def rootGrading (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
    (t : k⟦X⟧) (L : Type*) [Field L] (q : Lˣ) :
    ((I →₀ ℤ) → Submodule k⟦X⟧ (UhB k C t)) ×
      (Set (UhB k C t) → (I →₀ ℤ) → Set (UhB k C t)) ×
      ((I →₀ ℤ) → Submodule L (Uq L q (RootDatum.rootLattice C))) :=
  (UhB.gradedPart k C t, UhB.homogeneousPart k C t,
    Uq.gradedPart L q (RootDatum.rootLattice C))

end QuantumGroup
