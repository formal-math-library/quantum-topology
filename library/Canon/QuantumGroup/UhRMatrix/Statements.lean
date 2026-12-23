/-
The Drinfeld–Jimbo universal R-matrix of the h-adic quantum group: statement.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.Hadic.Quasitriangular
import Canon.RootSystem.ReducedWord

/-!
# The universal R-matrix of `U_h(𝔤)`: statement

The theorem of Drinfeld and Jimbo, in the product form over a reduced word of the longest
element of the Weyl group: the product `R = R̃ R̊` of the root part `QuantumGroup.UhB.rMatrix.quasi`
and of the Cartan part `R̊`, the inverse of `QuantumGroup.UhB.diagonalPart`, is a universal
R-matrix of the topological Hopf algebra `U_h(𝔤)`.
-/

namespace QuantumGroup

namespace UhB

/-- **The Drinfeld–Jimbo universal R-matrix.**  Let `C` be a Cartan datum of finite type on a
finite index set, the Cartan datum of a semisimple Lie algebra `𝔤`, and `w` a reduced word of the
longest element of its Weyl group.  In the `h`-adic quantum group `U_h(𝔤)` over `k⟦X⟧`, `h = X`,
for a field `k` of characteristic zero, taken at the parameter `t = -1` so that `q = e^h` and
`K_i = e^{d_i h H_i}` are the inverses of `UhB.q` and `UhB.K` and the coproduct is
`Δ E_i = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`, `Δ F_i = F_i ⊗̂ K_i + 1 ⊗̂ F_i`, the element `R = R̃ R̊` of the
completed tensor square, with

* `R̃ = ∏_β exp_{q_β⁻²} ((q_β - q_β⁻¹) • E_β ⊗̂ F_β)`, the product over the positive roots `β` in
  the order defined by `w`, with their root vectors `E_β`, `F_β` and `q_β = e^{h (β|β)/2}`,
* `R̊ = exp (h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)`, where `(c_ij)` is the inverse of the matrix
  `(d_i a_ij)`: the inverse of the diagonal part `exp (-h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)`
  at this parameter,

is a universal R-matrix: it is invertible, `R Δ(x) = Δᵒᵖ(x) R` for all `x`,
`(Δ ⊗̂ id) R = R₁₃ R₂₃` and `(id ⊗̂ Δ) R = R₁₃ R₁₂`.

Catalogue: qt-thm-drinfeld-jimbo-universal-r-matrix
First proved or stated (we believe): Kirillov, Reshetikhin (1990), q-Weyl group and a multiplicative formula for universal R-matrices; Levendorskii, Soibelman (1990), Some applications of the quantum Weyl groups. -/
theorem isUniversalRMatrix_rMatrix {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k]
    [CharZero k] (C : CartanDatum I) (hC : C.IsFiniteType) (w : List I)
    (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (comul k C (-1))
      (rMatrix.quasi k C (-1) w * ↑(diagonalPart k C (-1) hC)⁻¹) :=
  sorry

end UhB

end QuantumGroup
