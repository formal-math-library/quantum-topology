/-
The Drinfeld–Jimbo universal R-matrix of the h-adic quantum group: proof.
-/
import Canon.QuantumGroup.UhRMatrix.Statements
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiHexagon

/-!
# The universal R-matrix of `U_h(𝔤)`: proof

The product `R = R̃ R̊` of the root part and the Cartan part is a universal R-matrix of `U_h(𝔤)`.
The Cartan part is a bicharacter and conjugates the coproduct of the generators into a coproduct
twisted by the `K_i`, so that the axioms of a universal R-matrix for `R̃ R̊` reduce to four
properties of the root part `R̃` alone (`UhB.isUniversalRMatrix_mul_cartan`): it is invertible, it
commutes with the `H_i ⊗̂ 1 + 1 ⊗̂ H_i`, it intertwines the two twisted coproducts of the `E_i`
and of the `F_i`, and it satisfies the two hexagon identities twisted by the Cartan part.  The
last two are proved in `U_q(𝔤)` over the field of fractions of `k⟦X⟧`, where `R̃` is, degree by
degree, the canonical element of the pairing of the positive and negative parts, and transferred
to `U_h(𝔤)`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

/-- **The Drinfeld–Jimbo universal R-matrix** (Lyubashenko, Theorem 4.1.1): proof of
`UhB.isUniversalRMatrix_rMatrix`.

Route: the source gives no proof and refers to Kirillov–Reshetikhin, Khoroshkin–Tolstoy and
Levendorskii–Soibelman.  The proof here follows the construction of the quasi-R-matrix by
Lusztig and Jantzen.

* Reduction to the root part (`UhB.isUniversalRMatrix_mul_cartan`).  The Cartan part `R̊` is
  invertible (`UhB.isUnit_cartan`) and a bicharacter (`UhB.isBicharacter_cartan`), and by the
  source's Proposition 4.1.2 it conjugates `E_i ⊗̂ 1`, `1 ⊗̂ E_i`, `F_i ⊗̂ 1`, `1 ⊗̂ F_i` into
  `E_i ⊗̂ K_i`, `K_i ⊗̂ E_i`, `F_i ⊗̂ K_i⁻¹`, `K_i⁻¹ ⊗̂ F_i` (`UhB.cartan_mul_tmul_E_one`,
  `UhB.cartan_mul_tmul_one_E`, `UhB.cartan_mul_tmul_F_one`, `UhB.cartan_mul_tmul_one_F`).  Hence
  `R̃ R̊` is a universal R-matrix as soon as `R̃` is invertible, commutes with
  `H_i ⊗̂ 1 + 1 ⊗̂ H_i`, satisfies, in the notation of the source,
  `R̃ (E_i ⊗̂ K_i + 1 ⊗̂ E_i) = (E_i ⊗̂ K_i⁻¹ + 1 ⊗̂ E_i) R̃` and
  `R̃ (F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i) = (F_i ⊗̂ 1 + K_i ⊗̂ F_i) R̃`, and
  `(Δ ⊗̂ id) R̃ · R̊₁₃ = R̃₁₃ R̊₁₃ R̃₂₃`, `(id ⊗̂ Δ) R̃ · R̊₁₃ = R̃₁₃ R̊₁₃ R̃₁₂`.
* `R̃` is invertible, being congruent to `1` modulo `h` (`UhB.rMatrix.isUnit_quasi`), and
  commutes with `H_i ⊗̂ 1 + 1 ⊗̂ H_i`, each `E_β ⊗̂ F_β` having weight zero
  (`UhB.rMatrix.quasi_mul_H`).
* The relations with `E_i`, `F_i` (`UhB.rMatrix.quasi_mul_E`, `UhB.rMatrix.quasi_mul_F`) and the
  twisted hexagon identities (`UhB.rMatrix.isTwistedBicharacter_quasi`) are proved over the field
  of fractions `k⸨X⸩`, into whose base change `U_h(𝔤)` and its completed tensor powers embed by
  the Poincaré–Birkhoff–Witt theorem (`UhB.isTopologicalBasis_pbwFamily_of_isLongestWord`,
  `UhB.fracMk_injective_tensor`).  There the part of `R̃` of each height is the image of the
  corresponding part of the quasi-R-matrix of `U_q(𝔤)`, the canonical element of the pairing
  of `U⁺` and `U⁻`: this is the product formula for the quasi-R-matrix along a longest word
  (`Uq.quasiLevel_eq_sum_quasiTermField`, `UhB.fracTensor_ofUq_quasiLevel`), which rests on the
  orthogonality of the Poincaré–Birkhoff–Witt monomials for that pairing
  (`Uq.posForm_prod_rootVectorE_pow`).  The canonical element satisfies the relations with the
  generators (`Uq.one_tmul_E_mul_quasiLevel_succ`, `Uq.quasiLevel_succ_mul_F_tmul_one`) and the
  coproduct formulas (`Uq.quasiLevel_comul_fst`, `Uq.quasiLevel_comul_snd`), and the parts are
  summed in the `h`-adic topology (`UhB.rMatrix.hasSum_quasiPart`).

Departure: the statement is at the parameter `t = -1` of `UhB k C t`, where `UhB.q` and `UhB.K` are
the inverses of the source's `q` and `K_i`; the lemmas are proved for every `t` with nonzero
constant coefficient. -/
theorem isUniversalRMatrix_rMatrix_proved {I : Type*} [Fintype I] [DecidableEq I] (k : Type*)
    [Field k] [CharZero k] (C : CartanDatum I) (hC : C.IsFiniteType) (w : List I)
    (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (comul k C (-1))
      (rMatrix.quasi k C (-1) w * ↑(diagonalPart k C (-1) hC)⁻¹) := by
  have ht : constantCoeff (-1 : k⟦X⟧) ≠ 0 := by
    rw [map_neg, map_one]
    exact neg_ne_zero.mpr one_ne_zero
  exact isUniversalRMatrix_mul_cartan k (-1 : k⟦X⟧) hC.isUnit_det_pairing
    (rMatrix.isUnit_quasi k C (-1) w) (rMatrix.quasi_mul_H k C (-1) w)
    (rMatrix.quasi_mul_E k C (-1) ht hw) (rMatrix.quasi_mul_F k C (-1) ht hw)
    (rMatrix.isTwistedBicharacter_quasi k C (-1) ht hw)

end UhB

end QuantumGroup
