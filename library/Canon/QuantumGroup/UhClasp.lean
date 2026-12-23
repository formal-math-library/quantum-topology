/-
The clasp element and the quasi-clasp element of the h-adic quantum group.
-/
import Canon.Hadic.Core
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.QuantumGroup.UhHopf

/-!
# The clasp element and the quasi-clasp element of `U_h(𝔤)`

The clasp element `c = J_{C⁺}` of the quantized enveloping algebra `U_h(𝔤)` is the universal
invariant of the clasp bottom tangle `C⁺`, an element of the completed tensor square
`U_h(𝔤) ⊗̂ U_h(𝔤)`.  For a ribbon Hopf algebra with universal R-matrix `R` and antipode `S` it is
`(S ⊗̂ id)(R₂₁ R)`, the formula `Hadic.claspElement`, which this file specialises to `U_h(𝔤)`.
The quasi-clasp element is its product `Γ = c D²` with the square of the Cartan part `D` of the
R-matrix.

## Main definitions

* `QuantumGroup.UhB.claspElement k C hC w`: the clasp element `c`, for the universal R-matrix
  along the longest reduced word `w`.
* `QuantumGroup.UhB.quasiClaspElement k C hC w`: the quasi-clasp element `Γ = c D²`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The clasp element `c = J_{C⁺}` of the quantized enveloping algebra `U_h(𝔤)` of a Cartan
datum `C` of finite type: the universal invariant of the clasp bottom tangle `C⁺`, the bottom
tangle with two components known as the clasp, an element of the completed tensor square
`U_h(𝔤) ⊗̂ U_h(𝔤)`.  Here `U_h(𝔤)` is the `h`-adic quantum group `UhB k C (halfParameter k)` at
`v = e^{h/2}`, and `c` is given by the formula of the universal invariant of the clasp in a
ribbon Hopf algebra,

`c = (S ⊗̂ id)(R₂₁ R) = ∑ S(α) S(β') ⊗ α' β`,

with the antipode `S` of `U_h(𝔤)`, its universal R-matrix `R = D Θ⁻¹ = ∑ α ⊗ β = ∑ α' ⊗ β'`
along the longest reduced word `w`, and the flip `R₂₁` of `R`.

See more: habiro-le-unified-simple-lie p.45
See more: habiro-le-unified-simple-lie p.21
Convention: the universal invariant of the clasp is taken by its formula `(S ⊗̂ id)(R₂₁ R)`, in the completed tensor square rather than in the completed tensor power of order two; `w` is a reduced word of the longest element of the Weyl group, as in the source; `C` is any Cartan datum of finite type and `k` any commutative `ℚ`-algebra, where the source takes a simple Lie algebra over `ℂ`. -/
noncomputable def claspElement (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) :=
  Hadic.claspElement k (antipode k C (halfParameter k)) (universalRMatrix k C hC w)

/-- The quasi-clasp element `Γ = c D²` of the quantized enveloping algebra `U_h(𝔤)` of a Cartan
datum `C` of finite type: the product, in the completed tensor square `U_h(𝔤) ⊗̂ U_h(𝔤)`, of the
clasp element `c = claspElement k C hC w` and the square of the Cartan part
`D = exp ((h/2) • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)` of the universal R-matrix, where `(c_ij)`
is the inverse of the matrix `(d_i a_ij)` of the inner products of the simple roots.

See more: habiro-le-unified-simple-lie p.45
See more: habiro-le-unified-simple-lie p.21
Convention: `w` is a reduced word of the longest element of the Weyl group, as in the source; `C` is any Cartan datum of finite type and `k` any commutative `ℚ`-algebra, where the source takes a simple Lie algebra over `ℂ`. -/
noncomputable def quasiClaspElement (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) :=
  claspElement k C hC w * (diagonalPart k C (halfParameter k) hC :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) ^ 2

end UhB

end QuantumGroup
