/-
Tests for the universal R-matrix of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.UhRootVector
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.QuantumGroup.UhSl3RepTwist
import Canon.Lemmas.QuantumGroup.UhRootVectorTheta
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiHexagon
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.Hadic.RMatrixFlip
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the universal R-matrices `R̃ R̊` and `D Θ⁻¹` of `U_h(𝔤)`

## The representations in which the tests compute

The hypotheses shared by the tests in matrix representations are definitions of this file:
`IsVectorRep` (the vector representation `ρ` of rank one and a map `Φ` with
`Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`), `IsMixedRep` (with a map `Ξ` computing in `V ⊗ (V ⊗ V)`),
`IsTensorSqRep` (with a map `Ψ` computing in `(V ⊗ V) ⊗ (V ⊗ V)`), `IsVectorRepA2` (the vector
representation of `U_h(𝔰𝔩₃)`) and `IsTwistedPairA2` (that representation and its twist by the
diagram automorphism).  Each is satisfied: see `exists_map_rMatrix_vector`,
`exists_map_rMatrix_mixed`, `exists_map_quasiRMatrixOp_tensorSq`, `exists_map_rMatrix_typeA2`
and `exists_map_quasi_typeA2_twist`.  The matrices `upperA2`, `lowerA2` and `diagA2` are
`∑_(a < b) e_(ab) ⊗ e_(ba)`, `∑_(a < b) e_(ba) ⊗ e_(ab)` and `diag (e^{s h (δ_ab - 1/3)})` on
the tensor square of a three-dimensional space, and `termCoeff` is the scalar
`(-1)^n v_i^{-n (n - 1)/2} (v_i - v_i⁻¹)^n` of a term of the quasi-R-matrix.

## `QuantumGroup.UhB.rMatrix`, the product `R̃ R̊`, and its root part `QuantumGroup.UhB.rMatrix.quasi`

* The theorem of Drinfeld and Jimbo at every parameter: in every finite type, over a field of
  characteristic zero and for every `t` with nonzero constant coefficient, along a reduced word
  of the longest element of the Weyl group `R̃ R̊` is a universal R-matrix of `UhB k C t`, that is,
  it is invertible, `R Δ(x) = Δᵒᵖ(x) R` for every `x`, `(Δ ⊗̂ id) R = R₁₃ R₂₃` and
  `(id ⊗̂ Δ) R = R₁₃ R₁₂`.  There the root part satisfies equation (4.1.4) of Lyubashenko's
  Proposition 4.1.3 on the generators, and the identities (4.1.2) and (4.1.3) twisted by the
  Cartan part.
* Lyubashenko's Proposition 4.1.2 in every finite type: `∑_i d_i c_ij a_il = δ_jl`, and the
  Cartan part at `s = -t` moves `E_l ⊗̂ 1`, `1 ⊗̂ E_l`, `F_l ⊗̂ 1`, `1 ⊗̂ F_l` across at the price
  of a factor `K_l^{∓1}` in the other tensor factor.  The Cartan part is invertible, fixed by
  the flip of the tensor factors, and satisfies `(Δ ⊗̂ id) D = D₁₃ D₂₃` and
  `(id ⊗̂ Δ) D = D₁₃ D₁₂`.
* The root part `R̃` is `1` at `t = 0`, where `p = 1`, and along the empty word; the Cartan part
  is `1` at `s = 0`, and `R̃ R̊` is `1` at `t = 0`.  At Lyubashenko's parameter `t = -1` the
  Cartan factor of `R̃ R̊` is `exp (h ∑ d_i c_ij d_j H_i ⊗̂ H_j)`.
* The root vectors of the root part are those of the sources: the homomorphism from `UhB k C t`
  to `UhB k C (-t)` that fixes the generators `E_i`, `F_i`, `H_i` carries the root vectors in `R̃`
  to the root vectors `UhB.posRootVector` and `UhB.negRootVector` of `UhB k C (-t)`, whose parameter
  is `p = e^{-t h}`, and its completed tensor square carries `R̃` to the ordered product of the
  `q`-exponentials of `(p_r - p_r⁻¹) E_r ⊗̂ F_r` in these root vectors; at `t = -1` this is
  Lyubashenko's `R̃` in the algebra at `q = e^h`.
* Lyubashenko's expansion (4.1.5): along a one-letter word `R̃` is the sum of the terms
  `p^{m (m - 1)} (p - p⁻¹)^m (m)_{p⁻²}! E_i^{(m)} ⊗̂ F_i^{(m)}`, with the divided powers at
  `p = e^{-t h d_i}`.
* For a Cartan datum of rank one, with symmetrizer `d`, the root part of the one-letter word is
  `exp_{p⁻²} ((p - p⁻¹) E ⊗̂ F)`, `p = e^{-t h d}`, and the Cartan part is
  `exp (s h (d/2) H ⊗̂ H)`.  In the vector representation `R̃ R̊` is the matrix
  `(1 + (p - p⁻¹) E ⊗ F) diag (u, u⁻¹, u⁻¹, u)` with `u = e^{-t h d / 2}`, the R-matrix of the
  vector representation of `U_q(𝔰𝔩₂)`.  This is stated for every representation `ρ` on `k⟦X⟧²`
  with the standard matrices of `E`, `F`, `H` and every algebra map `Φ` on the completed tensor
  square with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`; such `ρ` and `Φ` exist.  In that representation
  `R = R̃ R̊` satisfies `R Δ(x) = Δᵒᵖ(x) R` for `x = E`, `F`, `H`.
* At `t = -1` over `ℚ` the linear coefficients in `h` of two entries of this matrix are `2 d`
  and `d / 2`; in particular `R̃ R̊` is not `1`.
* The order of the two factors: in the product `V ⊗ (V ⊗ V)` of the vector representation and
  its tensor square, one entry of `R̃ R̊` is `(p - p⁻¹) p⁻¹` and the same entry of `R̊ R̃` is
  `p - p⁻¹`; at `t = -1` over `ℚ` its coefficient of `h²` is `-2 d²`, which is `0` for the other
  order.
* In the tensor square of the vector representation, where `E² ≠ 0`, the entry of `R̃` that
  carries `E² ⊗̂ F²` is `p (p - p⁻¹)² (p + p⁻¹)`; at `t = -1` over `ℚ` its coefficient of `h³` is
  `8 d³`, which is `-8 d³` for the `q`-exponential at the base `p²`.
* The order of the product in `R̃`: along the word `[i, i]`, which is not reduced, the root part
  is the product of the `q`-exponentials at `E_i ⊗̂ F_i` and at `(-F_i K_i⁻¹) ⊗̂ (-K_i E_i)`, in
  this order; in the vector representation its diagonal entries at (highest) ⊗ (lowest) and at
  (lowest) ⊗ (highest) are `1 + (p - p⁻¹)²` and `1`, with coefficients `4 d²` and `0` of `h²` at
  `t = -1` over `ℚ`; the product in the opposite order has the two exchanged.
* Rank two: along the word `[i, j, i]` with `a_ij = a_ji = -1` the root part is the product of
  three `q`-exponentials, at `E_i ⊗̂ F_i`, at the root vectors of `α_i + α_j` and at
  `E_j ⊗̂ F_j`: the braid operators at `p`, with `K⁻¹` in the place of `K`, satisfy
  `T_i T_j (E_i) = E_j` and `T_i T_j (F_i) = F_j`.
* The order of the product in `R̃`, in rank two: let `U_h(𝔰𝔩₃)` act on the first tensor factor
  by the vector representation and on the second by its twist by the diagram automorphism,
  where `F_0`, `F_1` act by `e_(21)`, `e_(10)`.  Along the reduced word `[0, 1, 0]` the entry
  of `R̃` at the row `(0, 2)` and the column `(2, 0)` is `p⁻² - 1`, with the coefficient `2` of
  `h²` at `t = -1` over `ℚ`; the product in the opposite order has `1 - p²` there, with the
  coefficient `-2`.
* The inverse matrix `(c_ij)` and the Cartan part in the types `B₂`, `G₂` and `A₂`, where the
  exponent matrices `(d_i c_ij d_j)` are `(1, 1; 1, 2)`, `(2, 3; 3, 6)` and
  `(2/3, 1/3; 1/3, 2/3)`.
* Independence of the reduced word, in the vector representation of `U_h(𝔰𝔩₃)`: along both
  reduced words `[0, 1, 0]` and `[1, 0, 1]` of the longest element the root part acts on the
  tensor square by `1 + (p - p⁻¹) ∑_(a < b) e_(ab) ⊗ e_(ba)`, `p = e^{-t h}`, although the root
  vectors of `α_0 + α_1` for the two words act by `e_(02)`, `e_(20)` and by `-p⁻¹ e_(02)`,
  `-p e_(20)`; the Cartan part at `s` acts by `diag (e^{s h (δ_ab - 1/3)})`, and `R̃ R̊` by
  `p^{-1/3} (p ∑_a e_(aa) ⊗ e_(aa) + ∑_(a ≠ b) e_(aa) ⊗ e_(bb) +
  (p - p⁻¹) ∑_(a < b) e_(ab) ⊗ e_(ba))`, the R-matrix of the vector representation of
  `U_q(𝔰𝔩₃)`; such a representation exists.

## `QuantumGroup.UhB.quasiRMatrixOp`

* The terms of `Θ` along any word tend to `0`, so `Θ` is their sum in the `h`-adic topology,
  and `Θ` is invertible; `Θ = 1` along the empty word and at `t = 0`.
* Along a one-letter word `Θ = ∑_n (-1)^n v^{-n (n - 1)/2} (v - v⁻¹)^n F^{(n)} ⊗̂ E^n`, the
  quasi-R-matrix of `U_h(𝔰𝔩₂)`; in the vector representation it is `1 - (v - v⁻¹) F ⊗ E`.
* The two product forms along a one-letter word: `Θ` is the flip of the root part `R̃` of the
  same word, the `q`-exponential `exp_{p⁻²} ((p - p⁻¹) F_i ⊗̂ E_i)` at `p = v⁻¹`.
* The product formula along every word: `Θ` is the product, from the last position of the word
  to the first, of the `q`-exponentials `exp_{v_r²} (-(v_r - v_r⁻¹) F_r ⊗̂ E_r)`, and `Θ⁻¹` is
  the flip of the root part `R̃` of the algebra at the parameter `-t`, carried to `UhB k C t` by
  the homomorphism that fixes the generators `E_i`, `F_i`, `H_i`.
* In the tensor square of the vector representation, where `E² ≠ 0`, the entry of `Θ` that
  carries `F^{(2)} ⊗̂ E²` is `v⁻¹ (v - v⁻¹)² (v + v⁻¹)`; at `t = 1` over `ℚ` its coefficient of
  `h³` is `-8 d³`, which is `0` without the factor `v^{-n (n - 1)/2}`.
* The order of the products `F_n` and `E_n`: along the word `[i, i]` the factors of the second
  position, the root vectors `-K_i⁻¹ E_i` and `-F_i K_i`, stand to the left of those of the
  first; in the vector representation `Θ` is `(1 - c E ⊗ F) (1 - c F ⊗ E)`, `c = v - v⁻¹`, with
  diagonal entries `1 + c²` at (highest) ⊗ (lowest) and `1` at (lowest) ⊗ (highest), of
  coefficients `4 d²` and `0` of `h²` at `t = 1` over `ℚ`; the products taken from the first
  position to the last have the two exchanged.
* Rank two: along the word `[i, j, i]` with `a_ij = a_ji = -1` the root vectors are `E_i`,
  `E_i E_j - v_i⁻¹ E_j E_i`, `E_j` and `F_i`, `F_j F_i - v_i F_i F_j`, `F_j`; in the vector
  representation of `U_h(𝔰𝔩₃)`, along both reduced words `[0, 1, 0]` and `[1, 0, 1]` of the
  longest element, `Θ = 1 - (v - v⁻¹) ∑_(a < b) e_(ba) ⊗ e_(ab)`.
* The order of the products in rank two: with the vector representation of `U_h(𝔰𝔩₃)` on the
  first tensor factor and its twist by the diagram automorphism on the second, where `E_0`,
  `E_1` act by `e_(12)`, `e_(01)`, the term of `Θ` along `[0, 1, 0]` at the triple `(1, 0, 1)`
  is `(v - v⁻¹)² F_1 F_0 ⊗̂ E_1 E_0` and acts by `(v - v⁻¹)² e_(20) ⊗ e_(02)`, and the entry of
  `Θ` at the row `(2, 0)` and the column `(0, 2)` is `v² - 1`; at `t = 1` over `ℚ` the
  coefficients of `h²` are `4` and `2`.  With the products taken from the first position to
  the last the term acts by `0` and the entry is `1 - v⁻²`.
* The root vectors in `Θ`, in rank two: for the same pair of representations the term of `Θ`
  along `[0, 1, 0]` at the triple `(0, 1, 0)`, which carries the root vectors of `α_0 + α_1`,
  acts by `(v - v⁻¹) v⁻¹ e_(20) ⊗ e_(02)`, with the coefficient `-2` of `h²` at `t = 1` over `ℚ`;
  with the root vectors for the inverse parameter the scalar is `(v - v⁻¹) v`, with the
  coefficient `2`.

## `QuantumGroup.UhB.rMatrixOp`

* Universality: in every finite type, over a field of characteristic zero and for every `t`
  with nonzero constant coefficient, among them Habiro and Lê's `t = 1/2`, `D Θ⁻¹` along a
  reduced word of the longest element of the Weyl group is a universal R-matrix of `UhB k C t`:
  it is invertible, `R Δ(x) = Δᵒᵖ(x) R` for every `x`, `(Δ ⊗̂ id) R = R₁₃ R₂₃` and
  `(id ⊗̂ Δ) R = R₁₃ R₁₂`.
* Along a one-letter word, in every finite type, `D Θ⁻¹` is `(R₂₁)⁻¹` for the element
  `R = R̃ R̊` of the same word, its two-sided inverse being the flip `R₂₁`; the inverse of the
  flip of a universal R-matrix is a universal R-matrix, which gives the universality in rank
  one a second time.
* `R Θ = D`; along the empty word `R = D`, and `R = 1` at `t = 0`.  At `t = 1/2` it is Habiro
  and Lê's `D Θ⁻¹` in their letters: `exp ((h/2) ∑_α H_α ⊗̂ H̆_α / d_α)` times the inverse of `Θ`.
* Formula (70) of Habiro and Lê in every finite type: the Cartan part `D`, at `s = t`,
  satisfies `D (x ⊗̂ y) = (x K_{|y|} ⊗̂ K_{|x|} y) D` for `x = E_l` and `y = 1`, for `x = 1` and
  `y = E_m`, and for `x = E_l` and `y = E_m`; `D` is fixed by the flip of the tensor factors.
* In the vector representation of rank one the R-matrix of the one-letter word is
  `diag (u, u⁻¹, u⁻¹, u) (1 + (v - v⁻¹) F ⊗ E)`, `u = e^{t h d / 2}`, `v = u²`; it satisfies
  `R Δ(x) = Δᵒᵖ(x) R` for `x = E`, `F`, `H`, and it is the inverse of the flip of the image of
  `R̃ R̊`.
* At `t = 1` over `ℚ`, linear coefficients in `h` of two entries are `d / 2` and `2 d`.
* The order of the two factors: in the product `V ⊗ (V ⊗ V)` of the vector representation and
  its tensor square, one entry of `D Θ⁻¹` is `v⁻¹ (v - v⁻¹)` and the same entry of `Θ⁻¹ D` is
  `v - v⁻¹`; at `t = 1` over `ℚ` its coefficient of `h²` is `-2 d²`, which is `0` for the other
  order.
* In the vector representation of `U_h(𝔰𝔩₃)`, along either reduced word of the longest
  element, `D Θ⁻¹` is `diag (e^{t h (δ_ab - 1/3)}) (1 + (v - v⁻¹) ∑_(a < b) e_(ba) ⊗ e_(ab))`,
  the R-matrix of the vector representation of `U_q(𝔰𝔩₃)` in its lower triangular form, and it
  is the inverse of the flip of the image of `R̃ R̊` along either reduced word.

## `QuantumGroup.UhB.diagonalPart`

* The diagonal part `D` is the Cartan factor `exp (s h ∑ d_i c_ij d_j H_i ⊗̂ H_j)` at `s = t`
  and its inverse the one at `s = -t`.  At `t = -1` the inverse of `D` is
  `exp (h ∑ d_i c_ij d_j H_i ⊗̂ H_j)`, the Cartan factor of the theorem of Drinfeld and Jimbo.
* Formula (69) of Habiro and Lê in their letters: `D = exp (t h ∑_α H_α ⊗̂ H̆_α / d_α)` with
  `H_α = d_i H_i` and `H̆_α / d_α = ∑_j c_ij d_j H_j`, a basis dual to the `H_α` for the inner
  product `(H_{α_i}, H_{α_l}) = d_i a_il`.
* Formula (70) in every finite type: `D (x ⊗̂ y) D⁻¹ = x K_{|y|} ⊗̂ K_{|x|} y` for `x ⊗̂ y` one of
  `E_l ⊗̂ 1`, `1 ⊗̂ E_l`, `F_l ⊗̂ 1`, `1 ⊗̂ F_l`, `H_l ⊗̂ 1`, `1 ⊗̂ H_l`; `D = D₂₁`;
  `(Δ ⊗̂ id) D = D₁₃ D₂₃` and `(id ⊗̂ Δ) D = D₁₃ D₁₂`.  For the inverse, Lyubashenko's
  Proposition 4.1.2: `D⁻¹ (E_l ⊗̂ 1) D = E_l ⊗̂ K_l⁻¹` and `D⁻¹ (F_l ⊗̂ 1) D = F_l ⊗̂ K_l`.
* In rank one, with symmetrizer `d`, `D = exp (t h (d / 2) H ⊗̂ H)`; at `t = 1` over `ℚ` its
  entries in the vector representation at (highest) ⊗ (highest) and at (highest) ⊗ (lowest)
  have the coefficients `d / 2` and `-d / 2` of `h`.
-/

namespace QuantumGroup

namespace UhB

namespace RMatrixSanity

open PowerSeries Kronecker

section Setting

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The vector representation of rank one, with its tensor square.**  `IsVectorRep k C t i ρ Φ`
says that `ρ` is a representation of `UhB k C t` on `k⟦X⟧²` in which `E_i`, `F_i`, `H_i` act by
the standard matrices of `𝔰𝔩₂`, and that the algebra map `Φ` on the completed tensor square is
`Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`: it computes in the tensor square `V ⊗ V` of the representation. -/
def IsVectorRep (i : I) (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧) : Prop :=
  ρ (E k C t i) = !![0, 1; 0, 0] ∧ ρ (F k C t i) = !![0, 0; 1, 0] ∧
    ρ (H k C t i) = !![1, 0; 0, -1] ∧ ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b

/-- **The product `V ⊗ (V ⊗ V)`.**  `IsMixedRep k C t i ρ Φ Ξ` says that `ρ` and `Φ` are as in
`IsVectorRep` and that the algebra map `Ξ` on the completed tensor square is
`Ξ (a ⊗̂ b) = ρ a ⊗ₖ Φ (Δ b)`: it computes in the product of the vector representation and its
tensor square `x ↦ Φ (Δ x)`. -/
def IsMixedRep (i : I) (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧) : Prop :=
  IsVectorRep k C t i ρ Φ ∧ ∀ a b, Ξ (Hadic.tmul k a b) = ρ a ⊗ₖ Φ (comul k C t b)

/-- **The product `(V ⊗ V) ⊗ (V ⊗ V)`.**  `IsTensorSqRep k C t i ρ Φ Ψ` says that `ρ` and `Φ`
are as in `IsVectorRep` and that the algebra map `Ψ` on the completed tensor square is
`Ψ (a ⊗̂ b) = Φ (Δ a) ⊗ₖ Φ (Δ b)`: it computes in the tensor square of the representation
`x ↦ Φ (Δ x)`, in which `E² ≠ 0`. -/
def IsTensorSqRep (i : I) (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ψ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) k⟦X⟧) :
    Prop :=
  IsVectorRep k C t i ρ Φ ∧
    ∀ a b, Ψ (Hadic.tmul k a b) = Φ (comul k C t a) ⊗ₖ Φ (comul k C t b)

/-- The scalar `(-1)^n v_i^{-n (n - 1)/2} (v_i - v_i⁻¹)^n`, `v_i = e^{t h d_i}`, that a position
with the letter `i` and the exponent `n` contributes to a term of the quasi-R-matrix: the
scalar `(-1)^n v_i^{-n (n - 1)/2}` of its factor `F^{(n)}` times the scalar `(v_i - v_i⁻¹)^n` of
its factor `E^n`. -/
noncomputable def termCoeff (i : I) (n : ℕ) : k⟦X⟧ :=
  (-1) ^ n * (((q k t ^ C.d i) ^ (-(n.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧) *
    (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n

/-- **The vector representation of `U_h(𝔰𝔩₃)`, with its tensor square.**  `IsVectorRepA2 k t ρ Φ`
says that `ρ` is a representation of `UhB k (CartanDatum.typeA 2) t` on `k⟦X⟧³` in which
`E_0`, `E_1` act by the matrix units `e_(01)`, `e_(12)`, `F_0`, `F_1` by `e_(10)`, `e_(21)` and
`H_0`, `H_1` by `diag (1, -1, 0)`, `diag (0, 1, -1)`, and that the algebra map `Φ` on the
completed tensor square is `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`. -/
def IsVectorRepA2 (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t) (UhB k (CartanDatum.typeA 2) t)
      →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧) : Prop :=
  ρ (E k (CartanDatum.typeA 2) t 0) = Matrix.single 0 1 1 ∧
    ρ (E k (CartanDatum.typeA 2) t 1) = Matrix.single 1 2 1 ∧
    ρ (F k (CartanDatum.typeA 2) t 0) = Matrix.single 1 0 1 ∧
    ρ (F k (CartanDatum.typeA 2) t 1) = Matrix.single 2 1 1 ∧
    ρ (H k (CartanDatum.typeA 2) t 0) = Matrix.diagonal ![1, -1, 0] ∧
    ρ (H k (CartanDatum.typeA 2) t 1) = Matrix.diagonal ![0, 1, -1] ∧
    ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b

/-- The matrix `∑_(a < b) e_(ab) ⊗ e_(ba)` of the tensor square of a three-dimensional space:
the sum of `e_(01) ⊗ e_(10)`, `e_(02) ⊗ e_(20)` and `e_(12) ⊗ e_(21)`. -/
def upperA2 (R : Type*) [CommRing R] : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R :=
  (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) R) ⊗ₖ Matrix.single 1 0 1 +
    Matrix.single 0 2 1 ⊗ₖ Matrix.single 2 0 1 + Matrix.single 1 2 1 ⊗ₖ Matrix.single 2 1 1

/-- The matrix `∑_(a < b) e_(ba) ⊗ e_(ab)` of the tensor square of a three-dimensional space:
the sum of `e_(10) ⊗ e_(01)`, `e_(20) ⊗ e_(02)` and `e_(21) ⊗ e_(12)`. -/
def lowerA2 (R : Type*) [CommRing R] : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R :=
  (Matrix.single 1 0 1 : Matrix (Fin 3) (Fin 3) R) ⊗ₖ Matrix.single 0 1 1 +
    Matrix.single 2 0 1 ⊗ₖ Matrix.single 0 2 1 + Matrix.single 2 1 1 ⊗ₖ Matrix.single 1 2 1

/-- The diagonal matrix `diag (e^{s h (δ_ab - 1/3)})` of the tensor square of a
three-dimensional space: the entry at `e_a ⊗ e_b` is `e^{2 s h / 3}` for `a = b` and
`e^{- s h / 3}` for `a ≠ b`. -/
noncomputable def diagA2 (s : k⟦X⟧) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧ :=
  Matrix.diagonal fun ab : Fin 3 × Fin 3 =>
    ((q k (s * PowerSeries.C (algebraMap ℚ k (if ab.1 = ab.2 then 2 / 3 else -1 / 3))) :
      k⟦X⟧ˣ) : k⟦X⟧)

end Setting

section Trivial

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

omit [Fintype I] in
/-- At `t = 0`, where `p = 1`, the root part `R̃` along every word is `1`. -/
theorem quasi_zero (w : List I) : rMatrix.quasi k C 0 w = 1 := by
  have hq : q k (0 : k⟦X⟧) = 1 := by
    ext1
    rw [q_val, mul_zero, exp_subst_zero, Units.val_one]
  unfold rMatrix.quasi
  simp only [neg_zero, hq, one_pow, Units.val_one, inv_one, sub_self, zero_smul,
    Hadic.qExp_zero]
  simp

/-- At `s = 0` the Cartan part is `1`. -/
theorem cartan_zero (t : k⟦X⟧) : rMatrix.cartan k C t 0 = 1 := by
  unfold rMatrix.cartan
  rw [mul_zero, zero_smul, Hadic.exp_zero]

/-- The diagonal part `D` is the exponential `rMatrix.cartan` at `s = t`. -/
theorem coe_diagonalPart (t : k⟦X⟧) (hC : C.IsFiniteType) :
    ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
      Hadic.completedTensor k (UhB k C t) (UhB k C t)) = rMatrix.cartan k C t t :=
  rfl

/-- The inverse of the diagonal part, the Cartan factor `R̊` of the product `R̃ R̊`, is the
exponential `rMatrix.cartan` at `s = -t`. -/
theorem coe_inv_diagonalPart (t : k⟦X⟧) (hC : C.IsFiniteType) :
    (((diagonalPart k C t hC)⁻¹ : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
      Hadic.completedTensor k (UhB k C t) (UhB k C t)) = rMatrix.cartan k C t (-t) :=
  rfl

omit [Fintype I] in
/-- Along the empty word the root part `R̃` is the empty product `1`. -/
theorem quasi_nil (t : k⟦X⟧) : rMatrix.quasi k C t [] = 1 :=
  rfl

omit [Fintype I] in
/-- The root vectors `E_r` of the root part `R̃` are the root vectors of the algebra at the
parameter `-t`: the homomorphism from `UhB k C t` to `UhB k C (-t)` that fixes the generators
`E_i`, `F_i`, `H_i` carries the root vector `UhB.posRootVectorInv` of `R̃` at the position `r` of
a word `w`, formed with the braid operators at `p = e^{-t h}` and with `K_i⁻¹` in the place of
`K_i`, to the root vector `UhB.posRootVector` of `UhB k C (-t)`, whose own parameter is `p` and
whose `K_i` is the image of `K_i⁻¹`. -/
theorem negHom_quasi_rootVectorE (t : k⟦X⟧) (w : List I) (r : Fin w.length) :
    negHom k C t (posRootVectorInv k C t w r) = posRootVector k C (-t) w r := by
  unfold posRootVectorInv
  rw [map_rootVectorE]
  unfold posRootVector
  simp only [negHom_E, negHom_F, negHom_K, negHom_K_inv]

omit [Fintype I] in
/-- The root vectors `F_r` of the root part `R̃` are the root vectors of the algebra at the
parameter `-t`: the homomorphism from `UhB k C t` to `UhB k C (-t)` that fixes the generators
carries the root vector `UhB.negRootVectorInv` of `R̃` to the root vector `UhB.negRootVector` of
`UhB k C (-t)`. -/
theorem negHom_quasi_rootVectorF (t : k⟦X⟧) (w : List I) (r : Fin w.length) :
    negHom k C t (negRootVectorInv k C t w r) = negRootVector k C (-t) w r := by
  unfold negRootVectorInv
  rw [map_rootVectorF]
  unfold negRootVector
  simp only [negHom_E, negHom_F, negHom_K, negHom_K_inv]

omit [Fintype I] in
/-- The root part `R̃` in the root vectors of the sources: the completed tensor square of the
homomorphism from `UhB k C t` to `UhB k C (-t)` that fixes the generators carries the root part
`R̃` of `UhB k C t` along a word `w` to the product, over the positions `r` of `w` from first to
last, of the `q`-exponentials `exp_{p_r⁻²} ((p_r - p_r⁻¹) E_r ⊗̂ F_r)` in the root vectors
`UhB.posRootVector` and `UhB.negRootVector` of `UhB k C (-t)`, the algebra whose parameter is
`p = e^{-t h}`.  At `t = -1` this is Lyubashenko's `R̃` in the algebra at `q = e^h`, with its own
`K_i` and root vectors. -/
theorem completedTensorMap_negHom_quasi (t : k⟦X⟧) (w : List I) :
    Hadic.completedTensorMap k (negHom k C t) (negHom k C t) (rMatrix.quasi k C t w) =
      (List.ofFn fun r : Fin w.length =>
        Hadic.qExp k (((q k (-t) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-t) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (-t) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (posRootVector k C (-t) w r) (negRootVector k C (-t) w r))).prod := by
  rw [rMatrix.quasi, map_list_prod, List.map_ofFn]
  congr 2
  funext r
  obtain ⟨c, hc⟩ := exists_q_pow_sub_inv_eq k (-t) (C.d (w.get r))
  rw [Function.comp_apply, Hadic.map_qExp k _ _ (isUnit_prod_sum_range_q_pow k (-t) _)
      ⟨c • _, by rw [hc, mul_smul]⟩, map_smul,
    Hadic.completedTensorMap_tmul, negHom_quasi_rootVectorE, negHom_quasi_rootVectorF]

/-- In Lyubashenko's normalisation `t = -1` the R-matrix `R̃ R̊` is the product of the root part
and of the Cartan part at `s = 1`, the element `exp (h ∑ d_i c_ij d_j H_i ⊗̂ H_j)`. -/
theorem rMatrix_neg_one (hC : C.IsFiniteType) (w : List I) :
    rMatrix k C (-1) hC w = rMatrix.quasi k C (-1) w * rMatrix.cartan k C (-1) 1 := by
  rw [rMatrix, coe_inv_diagonalPart, neg_neg]

/-- At `t = 0`, where `q = 1`, the R-matrix `R̃ R̊` along every word is `1`. -/
theorem rMatrix_zero (hC : C.IsFiniteType) (w : List I) : rMatrix k C 0 hC w = 1 := by
  rw [rMatrix, coe_inv_diagonalPart, quasi_zero, neg_zero, cartan_zero, mul_one]

end Trivial

section CartanGeneral

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} (t : k⟦X⟧)

/-- **Formula (70) of Habiro and Lê for `x = E_l`, `y = 1`**, in finite type of every rank: the
Cartan part `D`, at `s = t`, satisfies `D (E_l ⊗̂ 1) = (E_l ⊗̂ K_l) D`. -/
theorem cartan_self_mul_tmul_E_one (hC : C.IsFiniteType) (l : I) :
    rMatrix.cartan k C t t * Hadic.tmul k (E k C t l) 1 =
      Hadic.tmul k (E k C t l) (K k C t l : UhB k C t) * rMatrix.cartan k C t t := by
  have h := cartan_mul_tmul_one_of_weight k t hC.isUnit_det_pairing t (a := E k C t l) (ε := 1)
    (l := l) fun i => by rw [one_mul, H_mul_E_sub]
  have hK : Hadic.exp k ((X * t : k⟦X⟧) • (((1 : ℤ) * C.d l : ℤ) • H k C t l)) =
      (K k C t l : UhB k C t) := by
    rw [K_eq_exp, ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul]
    congr 2
    push_cast
    rw [nsmul_eq_mul]
    ring
  rwa [hK] at h

/-- Formula (70) of Habiro and Lê for `x = 1`, `y = E_m`: `D (1 ⊗̂ E_m) = (K_m ⊗̂ E_m) D`. -/
theorem cartan_self_mul_tmul_one_E (hC : C.IsFiniteType) (m : I) :
    rMatrix.cartan k C t t * Hadic.tmul k 1 (E k C t m) =
      Hadic.tmul k (K k C t m : UhB k C t) (E k C t m) * rMatrix.cartan k C t t := by
  have h := congrArg (Hadic.completedTensorComm k (UhB k C t) (UhB k C t))
    (cartan_self_mul_tmul_E_one k t hC m)
  rwa [map_mul, map_mul, completedTensorComm_cartan, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul] at h

/-- **Formula (70) of Habiro and Lê for `x = E_l`, `y = E_m`**, in finite type of every rank:
`D (E_l ⊗̂ E_m) = (E_l K_m ⊗̂ K_l E_m) D`, each factor carrying the `K` of the weight of the
other. -/
theorem cartan_self_mul_tmul_E_E (hC : C.IsFiniteType) (l m : I) :
    rMatrix.cartan k C t t * Hadic.tmul k (E k C t l) (E k C t m) =
      Hadic.tmul k (E k C t l * (K k C t m : UhB k C t)) ((K k C t l : UhB k C t) * E k C t m) *
        rMatrix.cartan k C t t := by
  have h : Hadic.tmul k (E k C t l) (E k C t m) =
      Hadic.tmul k (E k C t l) 1 * Hadic.tmul k 1 (E k C t m) := by
    rw [Hadic.tmul_mul_tmul, mul_one, one_mul]
  rw [h, ← mul_assoc, cartan_self_mul_tmul_E_one k t hC l, mul_assoc,
    cartan_self_mul_tmul_one_E k t hC m, ← mul_assoc, Hadic.tmul_mul_tmul]

end CartanGeneral

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [CharZero k]
  (C : CartanDatum I) (t : k⟦X⟧)

omit [DecidableEq I] in
/-- Every Cartan datum of rank one is of finite type, so the tests in rank one apply to each of
them. -/
theorem isFiniteType_of_subsingleton [Subsingleton I] (i : I) : C.IsFiniteType :=
  CartanDatum.IsLongestWord.isFiniteType C (C.isLongestWord_singleton i)

/-- **Equation (4.1.4) of Lyubashenko's Proposition 4.1.3 on the generators**, in finite type of
every rank, over a field of characteristic zero and for every `t` with nonzero constant
coefficient: along a reduced word of the longest element the root part satisfies
`R̃ (E_i ⊗̂ K_i⁻¹ + 1 ⊗̂ E_i) = (E_i ⊗̂ K_i + 1 ⊗̂ E_i) R̃`,
`R̃ (F_i ⊗̂ 1 + K_i ⊗̂ F_i) = (F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i) R̃` and commutes with
`H_i ⊗̂ 1 + 1 ⊗̂ H_i`: it intertwines the coproduct conjugated by the Cartan part with the
opposite coproduct conjugated by it. -/
theorem quasi_mul_twisted_comul (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) (i : I) :
    rMatrix.quasi k C t w *
          (Hadic.tmul k (E k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
            Hadic.tmul k (1 : UhB k C t) (E k C t i)) =
        (Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) +
          Hadic.tmul k (1 : UhB k C t) (E k C t i)) * rMatrix.quasi k C t w ∧
      rMatrix.quasi k C t w *
          (Hadic.tmul k (F k C t i) (1 : UhB k C t) +
            Hadic.tmul k (K k C t i : UhB k C t) (F k C t i)) =
        (Hadic.tmul k (F k C t i) (1 : UhB k C t) +
          Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i)) *
            rMatrix.quasi k C t w ∧
      rMatrix.quasi k C t w * (Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) =
        (Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) * rMatrix.quasi k C t w :=
  ⟨rMatrix.quasi_mul_E k C t ht hw i, rMatrix.quasi_mul_F k C t ht hw i,
    rMatrix.quasi_mul_H k C t w i⟩

/-- **Equations (4.1.2) and (4.1.3) of Lyubashenko's Proposition 4.1.3**, in the form
`(Δ ⊗̂ id) R̃ · R̊₁₃ = R̃₁₃ R̊₁₃ R̃₂₃` and `(id ⊗̂ Δ) R̃ · R̊₁₃ = R̃₁₃ R̊₁₃ R̃₁₂`, along a reduced
word of the longest element. -/
theorem isTwistedBicharacter_quasi (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) :
    Hadic.IsTwistedBicharacter k (comul k C t) (rMatrix.cartan k C t (-t))
      (rMatrix.quasi k C t w) :=
  rMatrix.isTwistedBicharacter_quasi k C t ht hw

/-- **The theorem of Drinfeld and Jimbo at every parameter.**  For a Cartan datum of finite
type, a reduced word `w` of the longest element of the Weyl group and every `t` with nonzero
constant coefficient, over a field of characteristic zero, the element `R̃ R̊` is a universal
R-matrix for the coproduct of `UhB k C t`: it is invertible, `R Δ(x) = Δᵒᵖ(x) R` for all `x`,
`(Δ ⊗̂ id) R = R₁₃ R₂₃` and `(id ⊗̂ Δ) R = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_rMatrix_of_isLongestWord (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrix k C t hC w) :=
  isUniversalRMatrix_mul_cartan k t hC.isUnit_det_pairing (rMatrix.isUnit_quasi k C t w)
    (rMatrix.quasi_mul_H k C t w) (rMatrix.quasi_mul_E k C t ht hw)
    (rMatrix.quasi_mul_F k C t ht hw) (rMatrix.isTwistedBicharacter_quasi k C t ht hw)

/-- Along a reduced word of the longest element the R-matrix `R̃ R̊` intertwines the coproduct
with its opposite: `R Δ(x) = Δᵒᵖ(x) R` for every `x` in `UhB k C t`. -/
theorem rMatrix_mul_comul (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) (x : UhB k C t) :
    rMatrix k C t hC w * comul k C t x =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t x) * rMatrix k C t hC w :=
  (isUniversalRMatrix_rMatrix_of_isLongestWord k C t hC ht hw).mul_comul x

end General

section RankOne

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

omit [Fintype I] in
/-- Along a one-letter word the factor `R̃` is the single `q`-exponential
`exp_{p⁻²} ((p - p⁻¹) • E_i ⊗̂ F_i)`, `p = e^{-t h d_i}`. -/
theorem quasi_singleton (i : I) :
    rMatrix.quasi k C t [i] =
      Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (E k C t i) (F k C t i)) := by
  have h : rMatrix.quasi k C t [i] =
      Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k
            (rootVectorE (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩)
            (rootVectorF (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩)) * 1 :=
    rfl
  rw [h, mul_one, rootVectorE_cons_zero, rootVectorF_cons_zero]

/-- The quantum factorial in the unbalanced numbers: `[m]_v! = v^(m (m - 1)/2) (m)_{v⁻²}!`, where
`(m)_p!` is the product of the numbers `(j)_p = 1 + p + ⋯ + p^(j - 1)` for `1 ≤ j ≤ m`. -/
theorem qFactorial_eq_zpow_mul_prod {R : Type*} [CommRing R] (v : Rˣ) (m : ℕ) :
    qFactorial v m = ((v ^ m.choose 2 : Rˣ) : R) *
      ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ l := by
  induction m with
  | zero => simp [qFactorial_zero]
  | succ m ih =>
    rw [qFactorial_succ, ih, Finset.prod_range_succ, Nat.choose_succ_succ', Nat.choose_one_right]
    have h : qInt v ((m : ℤ) + 1) =
        ((v ^ m : Rˣ) : R) * ∑ l ∈ Finset.range (m + 1), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ l := by
      have h' := qInt_natCast v (m + 1)
      rw [Nat.cast_add, Nat.cast_one] at h'
      rw [h', Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_add]
      congr 2
      ring
    rw [h, pow_add, Units.val_mul]
    ring

omit [Fintype I] in
/-- **Lyubashenko's formula (4.1.5).**  Along a one-letter word the factor `R̃` is the sum, in
the `h`-adic topology, of the terms `p^{m (m - 1)} (p - p⁻¹)^m (m)_{p⁻²}! • E_i^{(m)} ⊗̂ F_i^{(m)}`
over `m ≥ 0`: here `p = e^{-t h d_i}`, `(m)_{p⁻²}!` is the product of the numbers
`(j)_{p⁻²} = 1 + p⁻² + ⋯ + p^{-2 (j - 1)}` for `1 ≤ j ≤ m`, and `E_i^{(m)}`, `F_i^{(m)}` are the
divided powers at the parameter `p`.  This is the `q`-exponential of `(p - p⁻¹) • E_i ⊗̂ F_i` at
the base `p⁻²`, written in divided powers. -/
theorem hasSum_quasi_singleton (i : I) :
    Hadic.HasSum k
      (fun m : ℕ =>
        ((((q k (-t) ^ C.d i) ^ (m * (m - 1)) : k⟦X⟧ˣ) : k⟦X⟧) *
            (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m *
            ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
              (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) •
          Hadic.tmul k (dividedPowerB (q k (-t) ^ C.d i) (E k C t i) m)
            (dividedPowerB (q k (-t) ^ C.d i) (F k C t i) m))
      (rMatrix.quasi k C t [i]) := by
  obtain ⟨y, hy⟩ := exists_q_pow_sub_inv_eq k (-t) (C.d i)
  have h := Hadic.hasSum_tsum_smul_pow k
    (fun m : ℕ => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l))
    (x := (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
      Hadic.tmul k (E k C t i) (F k C t i))
    ⟨y • Hadic.tmul k (E k C t i) (F k C t i), by rw [hy, smul_smul]⟩
  rw [quasi_singleton,
    Hadic.qExp_eq_tsum_smul k _ (isUnit_prod_sum_range_q_pow k (-t) (C.d i))]
  have e : (fun m : ℕ =>
        ((((q k (-t) ^ C.d i) ^ (m * (m - 1)) : k⟦X⟧ˣ) : k⟦X⟧) *
            (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m *
            ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
              (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) •
          Hadic.tmul k (dividedPowerB (q k (-t) ^ C.d i) (E k C t i) m)
            (dividedPowerB (q k (-t) ^ C.d i) (F k C t i) m)) =
      fun m : ℕ => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
          (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) •
        ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (E k C t i) (F k C t i)) ^ m := by
    funext m
    have hF := qFactorial_eq_zpow_mul_prod (q k (-t) ^ C.d i) m
    have hu : IsUnit (qFactorial (q k (-t) ^ C.d i) m) :=
      isUnit_qFactorial_q_pow k (-t) (C.d i) m
    generalize (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) = φ at hF ⊢
    generalize q k (-t) ^ C.d i = p at hF hu ⊢
    have hφu : IsUnit φ := by
      rw [hF] at hu
      exact isUnit_of_mul_isUnit_right hu
    have hinv : Ring.inverse (qFactorial p m) =
        (((p ^ m.choose 2)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * Ring.inverse φ := by
      rw [hF, Ring.mul_inverse_rev, Ring.inverse_unit, mul_comm]
    have hsq : ((p ^ (m * (m - 1)) : k⟦X⟧ˣ) : k⟦X⟧) =
        ((p ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * ((p ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) := by
      rw [← Units.val_mul, ← pow_add, ← two_mul, Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    rw [Hadic.smul_tmul_pow, dividedPowerB, dividedPowerB, Hadic.smul_tmul, Hadic.tmul_smul,
      smul_smul, smul_smul, smul_smul, hinv, hsq]
    congr 1
    have h1 : φ * Ring.inverse φ = 1 := Ring.mul_inverse_cancel _ hφu
    have h2 : ((p ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * (((p ^ m.choose 2)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 :=
      Units.mul_inv _
    linear_combination
      ((((p ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * (((p ^ m.choose 2)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) + 1) *
        (((p : k⟦X⟧ˣ) : k⟦X⟧) - (((p⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) ^ m * φ * Ring.inverse φ *
          Ring.inverse φ) * h2 +
      ((((p : k⟦X⟧ˣ) : k⟦X⟧) - (((p⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) ^ m * Ring.inverse φ) * h1
  rw [e]
  exact h

variable [Subsingleton I]

/-- In rank one, with symmetrizer `d`, the matrix `(d a)` is `(2 d)`, its inverse is
`(1 / (2 d))`, and the Cartan factor is `exp (s h (d / 2) • H ⊗̂ H)`. -/
theorem cartan_rankOne (i : I) (s : k⟦X⟧) :
    rMatrix.cartan k C t s =
      Hadic.exp k ((X * s : k⟦X⟧) • ((PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) •
        Hadic.tmul k (H k C t i) (H k C t i))) := by
  unfold rMatrix.cartan
  rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i]
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have h : (C.d i : ℚ) * rMatrix.invPairing C i i * C.d i = C.d i / 2 := by
    rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, C.cartan_diag]
    push_cast
    field_simp
  rw [h]

/-- **The R-matrix `R̃ R̊` of `U_h(𝔰𝔩₂)` in the vector representation.**  For a Cartan datum of
rank one, every representation `ρ` on `k⟦X⟧²` with the standard matrices of `E`, `F`, `H` and
every algebra map `Φ` on the completed tensor square with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b` send the
product `R̃ R̊` of the root part of the one-letter word and the Cartan part at `s = -t` to
`(1 + (p - p⁻¹) E ⊗ F) diag (u, u⁻¹, u⁻¹, u)`, where
`p = e^{-t h d}` and `u = e^{-t h d / 2}`. -/
theorem map_rMatrix_vector (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (h : IsVectorRep k C t i ρ Φ) :
    Φ (rMatrix k C t hC [i]) =
      (1 + (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) *
        Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
          ((q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
            (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧) := by
  obtain ⟨hE, hF, hH, hΦ⟩ := h
  rw [rMatrix, coe_inv_diagonalPart, map_mul, quasi_singleton, cartan_rankOne k C t i,
    map_qExp_smul_tmul_E_F ρ Φ hΦ i hE hF _ (exists_q_pow_sub_inv_eq k (-t) (C.d i)),
    map_exp_smul_tmul_H_H ρ Φ hΦ i hH]

/-- A vector representation `ρ` and a map `Φ` with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b` exist, and the
image of the R-matrix `R̃ R̊` is the matrix `(1 + (p - p⁻¹) E ⊗ F) diag (u, u⁻¹, u⁻¹, u)`. -/
theorem exists_map_rMatrix_vector (hC : C.IsFiniteType) (i : I) :
    ∃ (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧),
      IsVectorRep k C t i ρ Φ ∧
      Φ (rMatrix k C t hC [i]) =
        (1 + (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
              (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) *
          Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
            ((q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
              (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧) :=
  ⟨rankOneRep k C t, Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t),
    ⟨rankOneRep_E k C t i, rankOneRep_F k C t i, rankOneRep_H k C t i,
      Hadic.tensorRep_tmul k _ _⟩,
    map_rMatrix_vector k C t hC i _ _ ⟨rankOneRep_E k C t i, rankOneRep_F k C t i,
      rankOneRep_H k C t i, Hadic.tensorRep_tmul k _ _⟩⟩

/-- The image of `R̃ R̊` in the vector representation, written with `x = e^{-t h d / 2}`
and its inverse `y`: it is `(1 + (x² - y²) E ⊗ F) diag (x, y, y, x)`, and `K` acts by
`diag (y², x²)`. -/
theorem map_rMatrix_vector_normal (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (h : IsVectorRep k C t i ρ Φ) :
    ∃ x y : k⟦X⟧, x * y = 1 ∧ ρ (K k C t i : UhB k C t) = !![y ^ 2, 0; 0, x ^ 2] ∧
      ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = !![x ^ 2, 0; 0, y ^ 2] ∧
      Φ (rMatrix k C t hC [i]) =
        (1 + (x ^ 2 - y ^ 2) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) *
          Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y := by
  obtain ⟨hE, hF, hH, hΦ⟩ := h
  have hp : q k (-t) ^ C.d i =
      q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) ^ 2 := (q_half_sq k (-t) (C.d i)).symm
  have hκ : q k t ^ C.d i = (q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) ^ 2)⁻¹ := by
    rw [← hp, q_neg_eq, inv_pow, inv_inv]
  refine ⟨((q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧),
    (((q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧),
    Units.mul_inv _, ?_, ?_, ?_⟩
  · rw [map_K_of_map_H k C t ρ i hH, hκ, inv_inv, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  · rw [map_K_inv_of_map_H k C t ρ i hH, hκ, inv_inv, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  · rw [map_rMatrix_vector k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩, hp, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    congr 2
    funext ab
    obtain ⟨a, b⟩ := ab
    fin_cases a <;> fin_cases b <;> simp [← q_neg_eq]

/-- In the vector representation `R = R̃ R̊` intertwines the coproduct of `E` with its
opposite: `Φ (R Δ(E)) = Φ (Δᵒᵖ(E) R)`. -/
theorem map_rMatrix_mul_comul_E (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrix k C t hC [i] * comul k C t (E k C t i)) =
      Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (E k C t i)) *
        (rMatrix k C t hC [i])) := by
  obtain ⟨x, y, hxy, hK, -, hR⟩ := map_rMatrix_vector_normal k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩
  rw [map_mul Φ (rMatrix k C t hC [i]) (comul k C t (E k C t i)),
    map_mul Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (E k C t i))),
    comul_E, map_add, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, map_add, hΦ, hΦ, hΦ, hΦ, hE, hK, map_one, hR]
  exact vector_intertwine_E x y hxy

/-- In the vector representation `R = R̃ R̊` intertwines the coproduct of `F` with its
opposite: `Φ (R Δ(F)) = Φ (Δᵒᵖ(F) R)`. -/
theorem map_rMatrix_mul_comul_F (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrix k C t hC [i] * comul k C t (F k C t i)) =
      Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (F k C t i)) *
        (rMatrix k C t hC [i])) := by
  obtain ⟨x, y, hxy, -, hK, hR⟩ := map_rMatrix_vector_normal k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩
  rw [map_mul Φ (rMatrix k C t hC [i]) (comul k C t (F k C t i)),
    map_mul Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (F k C t i))),
    comul_F, map_add, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, map_add, hΦ, hΦ, hΦ, hΦ, hF, hK, map_one, hR]
  exact vector_intertwine_F x y hxy

/-- In the vector representation `R = R̃ R̊` intertwines the coproduct of `H` with its
opposite: `Φ (R Δ(H)) = Φ (Δᵒᵖ(H) R)`. -/
theorem map_rMatrix_mul_comul_H (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrix k C t hC [i] * comul k C t (H k C t i)) =
      Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (H k C t i)) *
        (rMatrix k C t hC [i])) := by
  obtain ⟨x, y, -, -, -, hR⟩ := map_rMatrix_vector_normal k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩
  rw [map_mul Φ (rMatrix k C t hC [i]) (comul k C t (H k C t i)),
    map_mul Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (H k C t i))),
    comul_H, map_add, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, map_add, hΦ, hΦ, hH, map_one, hR]
  exact vector_intertwine_H _ x y

end RankOne

section Numeric

/-- In Lyubashenko's normalisation `t = -1`, over `ℚ`, in rank one with symmetrizer `d`: the
entry of `R̃ R̊` in the vector representation that carries `E ⊗ F` is
`(p - p⁻¹) u⁻¹ = 2 d h + ⋯`. -/
theorem coeff_one_map_rMatrix_vector_offDiag (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C (-1) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (-1)) (UhB ℚ C (-1)) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C (-1) ()) = !![0, 1; 0, 0]) (hF : ρ (F ℚ C (-1) ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C (-1) ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (rMatrix ℚ C (-1) hC [()]) (0, 1) (1, 0)) =
      2 * C.d () := by
  have hR := map_rMatrix_vector ℚ C (-1) hC () ρ Φ ⟨hE, hF, hH, hΦ⟩
  rw [neg_neg] at hR
  rw [hR, Matrix.mul_diagonal]
  have hA : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (0, 1) (1, 0) = c := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hq : ∀ s : ℚ⟦X⟧, constantCoeff ((q ℚ s : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := fun s => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact q_coeff_zero ℚ s
  rw [hA, coeff_one_mul, coeff_one_q_pow_sub_inv, constantCoeff_q_pow_sub_inv, hq]
  simp

/-- In Lyubashenko's normalisation `t = -1`, over `ℚ`, in rank one with symmetrizer `d`: the
first diagonal entry of `R̃ R̊` in the vector representation is
`u = e^{h d / 2} = 1 + (d / 2) h + ⋯`. -/
theorem coeff_one_map_rMatrix_vector_diag (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C (-1) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (-1)) (UhB ℚ C (-1)) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C (-1) ()) = !![0, 1; 0, 0]) (hF : ρ (F ℚ C (-1) ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C (-1) ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (rMatrix ℚ C (-1) hC [()]) (0, 0) (0, 0)) =
      C.d () / 2 := by
  have hR := map_rMatrix_vector ℚ C (-1) hC () ρ Φ ⟨hE, hF, hH, hΦ⟩
  rw [neg_neg] at hR
  rw [hR, Matrix.mul_diagonal]
  have hA : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (0, 0) (0, 0) = 1 := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  rw [hA, one_mul, q_coeff_one]
  simp

/-- `QuantumGroup.UhB.rMatrix` of the one-letter word is not `1` in Lyubashenko's
normalisation. -/
theorem rMatrix_neg_one_ne_one (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    rMatrix ℚ C (-1) hC [()] ≠ 1 := by
  intro h
  have h1 := coeff_one_map_rMatrix_vector_offDiag C hC (rankOneRep ℚ C (-1))
    (Hadic.tensorRep ℚ (rankOneRep ℚ C (-1)) (rankOneRep ℚ C (-1))) (rankOneRep_E ℚ C (-1) ())
    (rankOneRep_F ℚ C (-1) ()) (rankOneRep_H ℚ C (-1) ()) (Hadic.tensorRep_tmul ℚ _ _)
  rw [h, map_one] at h1
  simp at h1
  exact (C.d_pos ()).ne' h1

end Numeric

section Mixed

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) [Subsingleton I]

/-- The images of the two factors in `V ⊗ (V ⊗ V)`, for `Ξ (a ⊗̂ b) = ρ a ⊗ₖ Φ (Δ b)`: the root
part has the entry `p - p⁻¹` from (lowest) ⊗ (highest ⊗ highest) to
(highest) ⊗ (highest ⊗ lowest), and the Cartan part at `s = -t` is diagonal with the entries
`p⁻¹` and `1` at these two places. -/
theorem map_quasi_cartan_mixed (i : I) (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧)
    (h : IsMixedRep k C t i ρ Φ Ξ) :
    Ξ (rMatrix.quasi k C t [i]) (0, (0, 1)) (1, (0, 0)) =
        ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ∧
      ∃ D : Fin 2 × (Fin 2 × Fin 2) → k⟦X⟧,
        Ξ (rMatrix.cartan k C t (-t)) = Matrix.diagonal D ∧
        D (1, (0, 0)) = (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ∧ D (0, (0, 1)) = 1 := by
  obtain ⟨⟨hE, hF, hH, hΦ⟩, hΞ⟩ := h
  have hσF : Φ (comul k C t (F k C t i)) =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧), 0; 0, ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧)] :
            Matrix (Fin 2) (Fin 2) k⟦X⟧) +
        (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
    rw [comul_F, map_add, hΦ, hΦ, hF, map_one, map_K_inv_of_map_H k C t ρ i hH]
  refine ⟨?_, fun a => ((q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
    (![1, -1] a.1 * (![1, -1] a.2.1 + ![1, -1] a.2.2))) : k⟦X⟧ˣ) : k⟦X⟧), ?_, ?_, ?_⟩
  · rw [quasi_singleton, map_qExp_smul_tmul_E_F_mixed ρ Φ Ξ i hE hΞ _
      (exists_q_pow_sub_inv_eq k (-t) (C.d i)), hσF]
    simp [Matrix.add_apply, Matrix.smul_apply]
  · rw [cartan_rankOne k C t i, map_exp_smul_tmul_H_H_mixed ρ Φ Ξ i hH hΦ hΞ]
  · have h2 : (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
        ((![1, -1] : Fin 2 → k⟦X⟧) 1 *
          ((![1, -1] : Fin 2 → k⟦X⟧) 0 + (![1, -1] : Fin 2 → k⟦X⟧) 0))) =
        2 • (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) := by
      simp
      ring
    dsimp only
    rw [h2, q_nsmul_eq, q_half_sq, q_neg_eq, inv_pow, inv_inv]
  · have h2 : (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
        ((![1, -1] : Fin 2 → k⟦X⟧) 0 *
          ((![1, -1] : Fin 2 → k⟦X⟧) 0 + (![1, -1] : Fin 2 → k⟦X⟧) 1))) = 0 := by
      simp
    have hq : q k (0 : k⟦X⟧) = 1 := by
      ext1
      rw [q_val, mul_zero, exp_subst_zero, Units.val_one]
    dsimp only
    rw [h2, hq, Units.val_one]

/-- **The order of the two factors.**  In `V ⊗ (V ⊗ V)`, for `Ξ (a ⊗̂ b) = ρ a ⊗ₖ Φ (Δ b)`, the
entry of `R̃ R̊` from (lowest) ⊗ (highest ⊗ highest) to (highest) ⊗ (highest ⊗ lowest) is
`(p - p⁻¹) p⁻¹`, `p = e^{-t h d}`. -/
theorem map_rMatrix_mixed (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧)
    (h : IsMixedRep k C t i ρ Φ Ξ) :
    Ξ (rMatrix k C t hC [i]) (0, (0, 1)) (1, (0, 0)) =
      (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  obtain ⟨⟨hE, hF, hH, hΦ⟩, hΞ⟩ := h
  obtain ⟨h1, D, hD, hD1, -⟩ := map_quasi_cartan_mixed k C t i ρ Φ Ξ ⟨⟨hE, hF, hH, hΦ⟩, hΞ⟩
  rw [rMatrix, coe_inv_diagonalPart, map_mul, hD, Matrix.mul_diagonal, h1, hD1]

/-- In the other order the entry is `p - p⁻¹`: the two factors do not commute, and `R̊ R̃` is
not `R̃ R̊`. -/
theorem map_cartan_mul_quasi_mixed (i : I) (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧)
    (h : IsMixedRep k C t i ρ Φ Ξ) :
    Ξ (rMatrix.cartan k C t (-t) * rMatrix.quasi k C t [i]) (0, (0, 1)) (1, (0, 0)) =
      ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  obtain ⟨⟨hE, hF, hH, hΦ⟩, hΞ⟩ := h
  obtain ⟨h1, D, hD, -, hD0⟩ := map_quasi_cartan_mixed k C t i ρ Φ Ξ ⟨⟨hE, hF, hH, hΦ⟩, hΞ⟩
  rw [map_mul, hD, Matrix.diagonal_mul, h1, hD0, one_mul]

/-- Such `ρ`, `Φ` and `Ξ` exist in rank one. -/
theorem exists_map_rMatrix_mixed (hC : C.IsFiniteType) (i : I) :
    ∃ (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
      (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
        Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧),
      IsMixedRep k C t i ρ Φ Ξ ∧
      Ξ (rMatrix k C t hC [i]) (0, (0, 1)) (1, (0, 0)) =
        (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
          (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  have h : IsMixedRep k C t i (rankOneRep k C t)
      (Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t))
      (Hadic.tensorRep k (rankOneRep k C t)
        ((Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)).comp (comul k C t))) :=
    ⟨⟨rankOneRep_E k C t i, rankOneRep_F k C t i, rankOneRep_H k C t i,
      Hadic.tensorRep_tmul k _ _⟩, Hadic.tensorRep_tmul k _ _⟩
  exact ⟨_, _, _, h, map_rMatrix_mixed k C t hC i _ _ _ h⟩

end Mixed

section MixedNumeric

/-- In Lyubashenko's normalisation `t = -1`, over `ℚ`, in rank one with symmetrizer `d`: that
entry of `R̃ R̊` in `V ⊗ (V ⊗ V)` is `(q - q⁻¹) q⁻¹ = 2 d h - 2 d² h² + ⋯`, `q = e^{d h}`; for the
product `R̊ R̃` in the other order the coefficient of `h²` is `0`. -/
theorem coeff_two_map_rMatrix_mixed (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C (-1) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (-1)) (UhB ℚ C (-1)) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (Ξ : Hadic.completedTensor ℚ (UhB ℚ C (-1)) (UhB ℚ C (-1)) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℚ⟦X⟧)
    (h : IsMixedRep ℚ C (-1) () ρ Φ Ξ) :
    coeff 2 (Ξ (rMatrix ℚ C (-1) hC [()]) (0, (0, 1)) (1, (0, 0))) =
      -(2 * (C.d () : ℚ) ^ 2) := by
  have h := map_rMatrix_mixed ℚ C (-1) hC () ρ Φ Ξ h
  rw [neg_neg] at h
  have hxy : ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 :=
    Units.mul_inv _
  have key : (((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) *
      (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
      1 - (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2 := by
    linear_combination hxy
  rw [h, key, map_sub, coeff_q_one_pow_inv_pow, coeff_one]
  norm_num [Nat.factorial]
  ring

end MixedNumeric

section Quasi

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The term of the quasi-R-matrix at the family `n` is a multiple of `h ^ (∑ r, n r)`. -/
theorem exists_term_eq_smul (w : List I) (n : Fin w.length → ℕ) :
    ∃ y : Hadic.completedTensor k (UhB k C t) (UhB k C t),
      quasiRMatrixOp.term k C t w n = (X ^ (∑ r, n r) : k⟦X⟧) • y := by
  choose c hc using fun r : Fin w.length => exists_q_pow_sub_inv_eq k t (C.d (w.get r))
  rw [quasiRMatrixOp.term, Hadic.prod_reverse_ofFn_smul k
    (fun r => (((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
      (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r), Hadic.tmul_smul]
  have h : (∏ r, (((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
      (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) =
      X ^ (∑ r, n r) * ∏ r, c r ^ n r := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => by rw [hc r, mul_pow]
  rw [h, mul_smul]
  exact ⟨_, rfl⟩

/-- The term of the quasi-R-matrix at the family `n = 0` is `1`. -/
theorem term_zero (w : List I) : quasiRMatrixOp.term k C t w 0 = 1 := by
  simp [quasiRMatrixOp.term, dividedPower_zero, Hadic.tmul_one_one]

/-- The terms of the quasi-R-matrix along any word form a `0`-convergent family. -/
theorem isZeroConvergent_term (w : List I) :
    Hadic.IsZeroConvergent k (quasiRMatrixOp.term k C t w) :=
  Hadic.isZeroConvergent_of_X_pow_sum_smul k (exists_term_eq_smul k C t w)

/-- The quasi-R-matrix along any word is the sum of its terms in the `h`-adic topology: the
default value of the sum is not taken. -/
theorem hasSum_quasiRMatrixOp (w : List I) :
    Hadic.HasSum k (quasiRMatrixOp.term k C t w) (quasiRMatrixOp k C t w) :=
  (isZeroConvergent_term k C t w).hasSum_tsum k

/-- The quasi-R-matrix along any word is invertible. -/
theorem isUnit_quasiRMatrixOp (w : List I) : IsUnit (quasiRMatrixOp k C t w) :=
  Hadic.isUnit_of_hasSum_of_X_pow_sum_smul k (hasSum_quasiRMatrixOp k C t w) (term_zero k C t w)
    (exists_term_eq_smul k C t w)

/-- Along the empty word the quasi-R-matrix is `1`. -/
theorem quasiRMatrixOp_nil : quasiRMatrixOp k C t [] = 1 := by
  rw [quasiRMatrixOp, Hadic.tsum_eq_of_eq_zero k 0 fun j hj =>
    absurd (funext fun r => absurd r.2 (Nat.not_lt_zero _)) hj]
  exact term_zero k C t []

/-- At `t = 0`, where `v = 1`, the quasi-R-matrix along every word is `1`. -/
theorem quasiRMatrixOp_zero (w : List I) : quasiRMatrixOp k C 0 w = 1 := by
  have hq : q k (0 : k⟦X⟧) = 1 := by
    ext1
    rw [q_val, mul_zero, exp_subst_zero, Units.val_one]
  rw [quasiRMatrixOp, Hadic.tsum_eq_of_eq_zero k 0 fun n hn => ?_]
  · exact term_zero k C 0 w
  · obtain ⟨r, hr⟩ : ∃ r, n r ≠ 0 := by
      by_contra hcon
      exact hn (funext fun r => not_not.1 fun hr => hcon ⟨r, hr⟩)
    rw [quasiRMatrixOp.term]
    have h0 : (List.ofFn fun r : Fin w.length =>
        ((((q k 0 ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k 0 ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
          posRootVector k C 0 w r ^ n r).reverse.prod = 0 := by
      refine List.prod_eq_zero (List.mem_reverse.2 ((List.mem_ofFn' _ _).2 ⟨r, ?_⟩))
      simp [hq, zero_pow hr]
    rw [h0, Hadic.tmul_zero]

/-- Along a one-letter word the term of the family `n` is
`(-1)^n v^{-n (n - 1)/2} (v - v⁻¹)^n • F_i^{(n)} ⊗̂ E_i^n`, `v = e^{t h d_i}`. -/
theorem term_singleton (i : I) (n : Fin 1 → ℕ) :
    quasiRMatrixOp.term k C t [i] n =
      ((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧) *
          (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0) •
        Hadic.tmul k (dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0)) (E k C t i ^ n 0) := by
  have h : quasiRMatrixOp.term k C t [i] n =
      Hadic.tmul k
        ((((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k t ^ C.d i)
            (rootVectorF (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩)
            (n 0)) * 1)
        ((((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0) •
          rootVectorE (q k t) C (E k C t) (F k C t)
            (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
            (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩ ^
              n 0) * 1) := rfl
  rw [h, mul_one, mul_one, rootVectorE_cons_zero, rootVectorF_cons_zero, Hadic.smul_tmul,
    Hadic.tmul_smul, smul_smul]

/-- **The quasi-R-matrix of `U_h(𝔰𝔩₂)`.**  Along a one-letter word,
`Θ = ∑_n (-1)^n v^{-n (n - 1)/2} (v - v⁻¹)^n • F_i^{(n)} ⊗̂ E_i^n`, `v = e^{t h d_i}`. -/
theorem hasSum_quasiRMatrixOp_singleton (i : I) :
    Hadic.HasSum k
      (fun n : ℕ =>
        ((-1) ^ n * (((q k t ^ C.d i) ^ (-(n.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧) *
            (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n) •
          Hadic.tmul k (dividedPowerB (q k t ^ C.d i) (F k C t i) n) (E k C t i ^ n))
      (quasiRMatrixOp k C t [i]) := by
  have h := (hasSum_quasiRMatrixOp k C t [i]).comp_equiv k (Equiv.funUnique (Fin 1) ℕ).symm
  convert h using 2 with n
  rw [Function.comp_apply, term_singleton]
  rfl

/-- **The two product forms along a one-letter word.**  The quasi-R-matrix `Θ` of the word `[i]`
is the flip of the root part `R̃` of the same word: the sum of the terms
`(-1)^n v^{-n (n - 1)/2} (v - v⁻¹)^n • F_i^{(n)} ⊗̂ E_i^n` is the `q`-exponential
`exp_{p⁻²} ((p - p⁻¹) • F_i ⊗̂ E_i)` at `p = v⁻¹`. -/
theorem quasiRMatrixOp_singleton_eq_comm_quasi (i : I) :
    quasiRMatrixOp k C t [i] =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix.quasi k C t [i]) := by
  refine (hasSum_quasiRMatrixOp_singleton k C t i).unique k ?_
  have h := (hasSum_quasi_singleton k C t i).map k
    (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).toLinearMap
  rw [AlgHom.toLinearMap_apply] at h
  convert h using 2
  · rfl
  rename_i m
  have hu : IsUnit (qFactorial (q k t ^ C.d i) m) := isUnit_qFactorial_q_pow k t (C.d i) m
  have hp : q k (-t) ^ C.d i = (q k t ^ C.d i)⁻¹ := by rw [q_neg_eq, inv_pow]
  rw [hp]
  have hF := qFactorial_eq_zpow_mul_prod (q k t ^ C.d i)⁻¹ m
  rw [qFactorial_inv] at hF
  generalize (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
    ((((q k t ^ C.d i)⁻¹) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) = φ at hF ⊢
  generalize q k t ^ C.d i = v at hF hu ⊢
  have hsq : (((v⁻¹) ^ (m * (m - 1)) : k⟦X⟧ˣ) : k⟦X⟧) =
      (((v⁻¹) ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * (((v⁻¹) ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [← Units.val_mul, ← pow_add, ← two_mul, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have hz : ((v ^ (-(m.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧) =
      (((v⁻¹) ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have h1 : Ring.inverse (qFactorial v m) * ((((v⁻¹) ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * φ) = 1 := by
    rw [← hF]
    exact Ring.inverse_mul_cancel _ hu
  have hneg : (((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) - ((v : k⟦X⟧ˣ) : k⟦X⟧)) ^ m =
      (-1) ^ m * (((v : k⟦X⟧ˣ) : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m := by
    rw [← neg_sub, neg_pow]
  rw [AlgHom.toLinearMap_apply, map_smul, Hadic.completedTensorComm_tmul, dividedPowerB,
    dividedPowerB, dividedPowerB, qFactorial_inv, Hadic.smul_tmul, Hadic.smul_tmul,
    Hadic.tmul_smul, smul_smul, smul_smul, smul_smul, hz, hsq, inv_inv]
  congr 1
  rw [hneg]
  linear_combination
    (-((-1) ^ m * (((v⁻¹) ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) *
      (((v : k⟦X⟧ˣ) : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m * Ring.inverse (qFactorial v m))) * h1

/-- In the vector representation of rank one, where `E² = 0`, the quasi-R-matrix of the
one-letter word is `1 - (v - v⁻¹) F ⊗ E`: for every representation `ρ` with the standard
matrices of `E` and `F` and every algebra map `Φ` with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`. -/
theorem map_quasiRMatrixOp_vector (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (quasiRMatrixOp k C t [i]) =
      1 - (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  have hE2 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two]
  have h := (hasSum_quasiRMatrixOp_singleton k C t i).map_eq_sum_range k Φ.toLinearMap 2
    fun m hm => by
      rw [AlgHom.toLinearMap_apply, map_smul, hΦ, map_pow, hE, pow_eq_zero_of_le hm hE2,
        Matrix.kronecker_zero, smul_zero]
  rw [AlgHom.toLinearMap_apply] at h
  have c0 : Nat.choose 0 2 = 0 := rfl
  have c1 : Nat.choose 1 2 = 0 := rfl
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [AlgHom.toLinearMap_apply, dividedPower_zero, dividedPower_one, pow_zero, pow_one,
    c0, c1, Nat.cast_zero, neg_zero, zpow_zero, Units.val_one, mul_one, one_smul, neg_one_mul,
    Hadic.tmul_one_one, map_one]
  rw [neg_smul, map_neg, map_smul, hΦ, hF, hE]
  exact (sub_eq_add_neg _ _).symm

end Quasi

section Op

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- `R Θ = D`: the R-matrix `D Θ⁻¹` times the quasi-R-matrix is the diagonal part. -/
theorem rMatrixOp_mul_quasiRMatrixOp (hC : C.IsFiniteType) (w : List I) :
    rMatrixOp k C t hC w * quasiRMatrixOp k C t w =
      ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
        Hadic.completedTensor k (UhB k C t) (UhB k C t)) := by
  rw [rMatrixOp, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_quasiRMatrixOp k C t w), mul_one]

/-- Along the empty word the R-matrix `D Θ⁻¹` is its diagonal part `D`. -/
theorem rMatrixOp_nil (hC : C.IsFiniteType) :
    rMatrixOp k C t hC [] =
      ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
        Hadic.completedTensor k (UhB k C t) (UhB k C t)) := by
  rw [rMatrixOp, quasiRMatrixOp_nil, Ring.inverse_one, mul_one]

/-- At `t = 0`, where `v = 1`, the R-matrix `D Θ⁻¹` along every word is `1`. -/
theorem rMatrixOp_zero (hC : C.IsFiniteType) (w : List I) : rMatrixOp k C 0 hC w = 1 := by
  rw [rMatrixOp, coe_diagonalPart, quasiRMatrixOp_zero, Ring.inverse_one, mul_one]
  unfold rMatrix.cartan
  rw [mul_zero, zero_smul, Hadic.exp_zero]

/-- **The two R-matrices along a one-letter word.**  In every finite type the element `D Θ⁻¹`
of the word `[i]` is `(R₂₁)⁻¹` for the element `R = R̃ R̊` of the same word: the inverse of its
image under the flip of the completed tensor square. -/
theorem rMatrixOp_singleton_eq_inverse_comm_rMatrix (hC : C.IsFiniteType) (i : I) :
    rMatrixOp k C t hC [i] =
      Ring.inverse (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix k C t hC [i])) := by
  obtain ⟨u, hu⟩ := isUnit_quasiRMatrixOp k C t [i]
  rw [rMatrixOp, rMatrix, map_mul, ← quasiRMatrixOp_singleton_eq_comm_quasi,
    coe_inv_diagonalPart, completedTensorComm_cartan, ← coe_inv_diagonalPart k C t hC, ← hu,
    ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, inv_inv, Units.val_mul]

/-- The same in product form: along a one-letter word the element `D Θ⁻¹` and the flip of
`R̃ R̊` are inverse to each other, on both sides. -/
theorem rMatrixOp_singleton_mul_comm_rMatrix (hC : C.IsFiniteType) (i : I) :
    rMatrixOp k C t hC [i] *
          Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix k C t hC [i]) = 1 ∧
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix k C t hC [i]) *
          rMatrixOp k C t hC [i] = 1 := by
  have h : IsUnit (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix k C t hC [i])) :=
    ((rMatrix.isUnit_quasi k C t [i]).mul (Units.isUnit _)).map _
  rw [rMatrixOp_singleton_eq_inverse_comm_rMatrix]
  exact ⟨Ring.inverse_mul_cancel _ h, Ring.mul_inverse_cancel _ h⟩

variable [Subsingleton I]

/-- **The R-matrix `D Θ⁻¹` of `U_h(𝔰𝔩₂)` in the vector representation.**  For a Cartan datum of
rank one, every representation `ρ` on `k⟦X⟧²` with the standard matrices of `E`, `F`, `H` and
every algebra map `Φ` on the completed tensor square with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b` send the
R-matrix of the one-letter word to `diag (u, u⁻¹, u⁻¹, u) (1 + (v - v⁻¹) F ⊗ E)`, where
`v = e^{t h d}` and `u = e^{t h d / 2}`. -/
theorem map_rMatrixOp_vector (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (h : IsVectorRep k C t i ρ Φ) :
    Φ (rMatrixOp k C t hC [i]) =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
            (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) := by
  obtain ⟨hE, hF, hH, hΦ⟩ := h
  have hN : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) *
      ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) = 0 := by
    rw [← Matrix.mul_kronecker_mul]
    have h0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![0, 1; 0, 0] = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [h0, Matrix.kronecker_zero]
  have hu := isUnit_quasiRMatrixOp k C t [i]
  have h1 : Φ (Ring.inverse (quasiRMatrixOp k C t [i])) * Φ (quasiRMatrixOp k C t [i]) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  have h2 : Φ (quasiRMatrixOp k C t [i]) *
      (1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) = 1 := by
    rw [map_quasiRMatrixOp_vector k C t i ρ Φ hE hF hΦ, sub_mul, mul_add, mul_add, one_mul,
      mul_one, one_mul, smul_mul_smul_comm, hN, smul_zero, add_zero]
    abel
  rw [rMatrixOp, coe_diagonalPart, map_mul, left_inv_eq_right_inv h1 h2, cartan_rankOne k C t i,
    map_exp_smul_tmul_H_H ρ Φ hΦ i hH]

/-- The image of the R-matrix `D Θ⁻¹` in the vector representation, written with
`x = e^{t h d / 2}` and its inverse `y`: it is `diag (x, y, y, x) (1 + (x² - y²) F ⊗ E)`, and
`K` acts by `diag (x², y²)`. -/
theorem map_rMatrixOp_vector_normal (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (h : IsVectorRep k C t i ρ Φ) :
    ∃ x y : k⟦X⟧, x * y = 1 ∧ ρ (K k C t i : UhB k C t) = !![x ^ 2, 0; 0, y ^ 2] ∧
      ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = !![y ^ 2, 0; 0, x ^ 2] ∧
      Φ (rMatrixOp k C t hC [i]) =
        (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
          (1 + (x ^ 2 - y ^ 2) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) := by
  obtain ⟨hE, hF, hH, hΦ⟩ := h
  have hv : q k t ^ C.d i = q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) ^ 2 :=
    (q_half_sq k t (C.d i)).symm
  refine ⟨((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧),
    (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧),
    Units.mul_inv _, ?_, ?_, ?_⟩
  · rw [map_K_of_map_H k C t ρ i hH, hv, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  · rw [map_K_inv_of_map_H k C t ρ i hH, hv, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  · rw [map_rMatrixOp_vector k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩, hv, ← inv_pow,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    congr 2
    funext ab
    obtain ⟨a, b⟩ := ab
    fin_cases a <;> fin_cases b <;> simp [← q_neg_eq]

/-- In the vector representation the R-matrix `D Θ⁻¹` intertwines the coproduct of `E` with
its opposite: `Φ (R Δ(E)) = Φ (Δᵒᵖ(E) R)`. -/
theorem map_rMatrixOp_mul_comul_E (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrixOp k C t hC [i] * comul k C t (E k C t i)) =
      Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (E k C t i)) *
        rMatrixOp k C t hC [i]) := by
  obtain ⟨x, y, hxy, hK, -, hR⟩ := map_rMatrixOp_vector_normal k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩
  rw [map_mul, map_mul, comul_E, map_add, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, map_add, hΦ, hΦ, hΦ, hΦ, hE, hK, map_one, hR]
  exact vector_intertwine_op_E x y hxy

/-- In the vector representation the R-matrix `D Θ⁻¹` intertwines the coproduct of `F` with
its opposite: `Φ (R Δ(F)) = Φ (Δᵒᵖ(F) R)`. -/
theorem map_rMatrixOp_mul_comul_F (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrixOp k C t hC [i] * comul k C t (F k C t i)) =
      Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (F k C t i)) *
        rMatrixOp k C t hC [i]) := by
  obtain ⟨x, y, hxy, -, hK, hR⟩ := map_rMatrixOp_vector_normal k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩
  rw [map_mul, map_mul, comul_F, map_add, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, map_add, hΦ, hΦ, hΦ, hΦ, hF, hK, map_one, hR]
  exact vector_intertwine_op_F x y hxy

/-- In the vector representation the R-matrix `D Θ⁻¹` intertwines the coproduct of `H` with
its opposite: `Φ (R Δ(H)) = Φ (Δᵒᵖ(H) R)`. -/
theorem map_rMatrixOp_mul_comul_H (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrixOp k C t hC [i] * comul k C t (H k C t i)) =
      Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (H k C t i)) *
        rMatrixOp k C t hC [i]) := by
  obtain ⟨x, y, -, -, -, hR⟩ := map_rMatrixOp_vector_normal k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩
  rw [map_mul, map_mul, comul_H, map_add, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, map_add, hΦ, hΦ, hH, map_one, hR]
  exact vector_intertwine_op_H _ x y

/-- **The two R-matrices.**  In the vector representation the R-matrix `D Θ⁻¹` is the inverse
of the flip of the R-matrix `R̃ R̊`: `Φ (D Θ⁻¹) Φ ((R̃ R̊)₂₁) = 1`. -/
theorem map_rMatrixOp_mul_map_comm_rMatrix (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrixOp k C t hC [i]) *
      Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (rMatrix k C t hC [i])) = 1 := by
  have hu : q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) =
      (q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ := by
    rw [neg_mul, q_neg_eq]
  have hv : q k t ^ C.d i = q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) ^ 2 :=
    (q_half_sq k t (C.d i)).symm
  have hp : q k (-t) ^ C.d i = (q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ ^ 2 := by
    rw [← hu]
    exact (q_half_sq k (-t) (C.d i)).symm
  have hΨ : ∀ a b,
      ((Matrix.reindexAlgEquiv k⟦X⟧ k⟦X⟧ (Equiv.prodComm (Fin 2) (Fin 2))).toAlgHom.comp
      (Φ.comp (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)))) (Hadic.tmul k a b) =
      ρ a ⊗ₖ ρ b := fun a b => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Hadic.completedTensorComm_tmul, hΦ]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp [mul_comm]
  have h1 := map_rMatrix_vector k C t hC i ρ _ ⟨hE, hF, hH, hΨ⟩
  have h2 : Φ (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
      (rMatrix k C t hC [i])) =
      Matrix.reindex (Equiv.prodComm (Fin 2) (Fin 2)) (Equiv.prodComm (Fin 2) (Fin 2))
        (((Matrix.reindexAlgEquiv k⟦X⟧ k⟦X⟧ (Equiv.prodComm (Fin 2) (Fin 2))).toAlgHom.comp
          (Φ.comp (Hadic.completedTensorComm k (UhB k C t) (UhB k C t))))
            (rMatrix k C t hC [i])) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp
  rw [h2, h1, map_rMatrixOp_vector k C t hC i ρ Φ ⟨hE, hF, hH, hΦ⟩, hv, hp, inv_pow, inv_inv,
    ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  have e1 : (fun ab : Fin 2 × Fin 2 =>
      ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
        (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧)) =
      fun ab => if ab.1 = ab.2 then
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    funext ab
    obtain ⟨a, b⟩ := ab
    fin_cases a <;> fin_cases b <;> simp [← q_neg_eq]
  have e2 : (fun ab : Fin 2 × Fin 2 =>
      ((q k (-t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
        (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧)) =
      fun ab => if ab.1 = ab.2 then
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) else
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) := by
    funext ab
    obtain ⟨a, b⟩ := ab
    fin_cases a <;> fin_cases b <;> simp [← q_neg_eq]
  rw [e1, e2]
  exact vector_op_mul_flip _ _ (Units.mul_inv _)

end Op

section OpUniversal

variable {I : Type*} [Fintype I] [DecidableEq I] [Subsingleton I] (k : Type*) [Field k]
  [CharZero k] (C : CartanDatum I) (t : k⟦X⟧)

/-- **The element `D Θ⁻¹` of `U_h(𝔰𝔩₂)` is a universal R-matrix.**  For a Cartan datum of rank
one, over a field of characteristic zero and for every `t` with nonzero constant coefficient,
among them Habiro and Lê's `t = 1/2`, the element `D Θ⁻¹` of the one-letter word, the reduced
word of the longest element, is a universal R-matrix for the coproduct of `UhB k C t`: it is
invertible, `R Δ(x) = Δᵒᵖ(x) R` for all `x`, `(Δ ⊗̂ id) R = R₁₃ R₂₃` and
`(id ⊗̂ Δ) R = R₁₃ R₁₂`.  It is the second universal R-matrix `(R₂₁)⁻¹` of the element
`R = R̃ R̊` of the theorem of Drinfeld and Jimbo. -/
theorem isUniversalRMatrix_rMatrixOp_singleton (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) (i : I) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrixOp k C t hC [i]) := by
  rw [rMatrixOp_singleton_eq_inverse_comm_rMatrix]
  exact (isUniversalRMatrix_rMatrix_of_isLongestWord k C t hC ht
    (C.isLongestWord_singleton i)).inverse_completedTensorComm k

end OpUniversal

section OpWord

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The product formula of the quasi-R-matrix.**  Along every word `w` the sum `Θ` is the
product, from the last position of `w` to the first, of the `q`-exponentials
`exp_{v_r²} (-(v_r - v_r⁻¹) • F_r ⊗̂ E_r)`, where `v_r = e^{t h d_i}` for the letter `i` at the
position `r` and `E_r`, `F_r` are the root vectors of `w` at that position. -/
theorem quasiRMatrixOp_eq_prod_qExp (w : List I) :
    quasiRMatrixOp k C t w =
      (List.ofFn fun r : Fin w.length =>
        Hadic.qExp k ((((q k t ^ C.d (w.get r)) ^ (-2 : ℤ))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
          (-((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (negRootVector k C t w r) (posRootVector k C t w r)))).reverse.prod :=
  quasiRMatrixOp_eq_prod k C t w

/-- **The two product forms along every word.**  The inverse of `Θ` along `w` is the flip of
the image of the root part `R̃` of `w` in the algebra at the parameter `-t` under the
homomorphism that sends the generators `E_i`, `F_i`, `H_i` to those of `UhB k C t`. -/
theorem inverse_quasiRMatrixOp_eq_comm_map_quasi (w : List I) :
    Ring.inverse (quasiRMatrixOp k C t w) =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
          (rMatrix.quasi k C (-t) w)) :=
  inverse_quasiRMatrixOp k C t w

end OpWord

section OpLongest

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [CharZero k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The element `D Θ⁻¹` is a universal R-matrix.**  For a Cartan datum of finite type, a
reduced word `w` of the longest element of the Weyl group and every `t` with nonzero constant
coefficient, among them Habiro and Lê's `t = 1/2`, over a field of characteristic zero, the
element `D Θ⁻¹` along `w` is a universal R-matrix for the coproduct of `UhB k C t`: it is
invertible, `R Δ(x) = Δᵒᵖ(x) R` for all `x`, `(Δ ⊗̂ id) R = R₁₃ R₂₃` and
`(id ⊗̂ Δ) R = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_rMatrixOp_of_isLongestWord (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrixOp k C t hC w) :=
  isUniversalRMatrix_rMatrixOp k C t hC ht hw

/-- Habiro and Lê's case: at `t = 1/2`, where `v = e^{h/2}`, the element `D Θ⁻¹` along a
reduced word of the longest element is a universal R-matrix of `UhB k C t`. -/
theorem isUniversalRMatrix_rMatrixOp_of_two_mul_eq_one (hC : C.IsFiniteType) (ht : 2 * t = 1)
    {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrixOp k C t hC w) :=
  isUniversalRMatrix_rMatrixOp_of_isLongestWord k C t hC
    (fun h => by
      have h2 := congrArg constantCoeff ht
      rw [map_mul, h, mul_zero, map_one] at h2
      exact zero_ne_one h2) hw

end OpLongest

section OpNumeric

/-- At `t = 1`, over `ℚ`, in rank one with symmetrizer `d`: along the empty word the R-matrix
`D Θ⁻¹` is the Cartan part `D = exp (h (d/2) H ⊗̂ H)`, whose first diagonal entry in the
vector representation is `e^{h d / 2} = 1 + (d / 2) h + ⋯`. -/
theorem coeff_one_map_rMatrixOp_nil_diag (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (rMatrixOp ℚ C 1 hC []) (0, 0) (0, 0)) = C.d () / 2 := by
  rw [rMatrixOp_nil, coe_diagonalPart, cartan_rankOne ℚ C 1 () 1,
    map_exp_smul_tmul_H_H ρ Φ hΦ () hH, Matrix.diagonal_apply_eq, q_coeff_one]
  simp

/-- At `t = 1`, over `ℚ`, in rank one with symmetrizer `d`: the entry of the R-matrix `D Θ⁻¹`
of the vector representation that carries `F ⊗ E` is `u⁻¹ (v - v⁻¹) = 2 d h + ⋯`. -/
theorem coeff_one_map_rMatrixOp_vector_offDiag (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C 1 ()) = !![0, 1; 0, 0]) (hF : ρ (F ℚ C 1 ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (rMatrixOp ℚ C 1 hC [()]) (1, 0) (0, 1)) = 2 * C.d () := by
  rw [map_rMatrixOp_vector ℚ C 1 hC () ρ Φ ⟨hE, hF, hH, hΦ⟩, Matrix.diagonal_mul]
  have hA : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (1, 0) (0, 1) = c := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hq : ∀ s : ℚ⟦X⟧, constantCoeff ((q ℚ s : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := fun s => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact q_coeff_zero ℚ s
  rw [hA, coeff_one_mul, coeff_one_q_pow_sub_inv, constantCoeff_q_pow_sub_inv, hq]
  simp

end OpNumeric

section OpMixed

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) [Subsingleton I]

/-- The images of the two factors of `D Θ⁻¹` in `V ⊗ (V ⊗ V)`, for `Ξ (a ⊗̂ b) = ρ a ⊗ₖ Φ (Δ b)`:
the inverse of the quasi-R-matrix has the entry `v - v⁻¹` from (highest) ⊗ (lowest ⊗ highest)
to (lowest) ⊗ (highest ⊗ highest), `v = e^{t h d}`, and the Cartan part at `s = t` is diagonal
with the entries `1` and `v⁻¹` at these two places. -/
theorem map_inverse_quasiRMatrixOp_cartan_mixed (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧)
    (h : IsMixedRep k C t i ρ Φ Ξ) :
    Ξ (Ring.inverse (quasiRMatrixOp k C t [i])) (1, (0, 0)) (0, (1, 0)) =
        ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ∧
      ∃ D : Fin 2 × (Fin 2 × Fin 2) → k⟦X⟧,
        Ξ (rMatrix.cartan k C t t) = Matrix.diagonal D ∧
        D (0, (1, 0)) = 1 ∧ D (1, (0, 0)) = (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  obtain ⟨⟨hE, hF, hH, hΦ⟩, hΞ⟩ := h
  have hσE : Φ (comul k C t (E k C t i)) =
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) +
        (!![((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0; 0, (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)] :
          Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
    rw [comul_E, map_add, hΦ, hΦ, hE, map_one, map_K_of_map_H k C t ρ i hH]
  have hF2 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two]
  have hN : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ Φ (comul k C t (E k C t i))) *
      ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ Φ (comul k C t (E k C t i))) = 0 := by
    rw [← Matrix.mul_kronecker_mul, ← pow_two, hF2, Matrix.zero_kronecker]
  have hsum := (hasSum_quasiRMatrixOp_singleton k C t i).map_eq_sum_range k Ξ.toLinearMap 2
    fun m hm => by
      rw [AlgHom.toLinearMap_apply, map_smul, hΞ, dividedPowerB, map_smul, map_pow, hF,
        pow_eq_zero_of_le hm hF2, smul_zero, Matrix.zero_kronecker, smul_zero]
  rw [AlgHom.toLinearMap_apply] at hsum
  have c0 : Nat.choose 0 2 = 0 := rfl
  have c1 : Nat.choose 1 2 = 0 := rfl
  have hΘ : Ξ (quasiRMatrixOp k C t [i]) =
      1 - (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ Φ (comul k C t (E k C t i))) := by
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [AlgHom.toLinearMap_apply, dividedPower_zero, dividedPower_one, pow_zero, pow_one,
      c0, c1, Nat.cast_zero, neg_zero, zpow_zero, Units.val_one, mul_one, one_smul, neg_one_mul,
      Hadic.tmul_one_one, map_one]
    rw [neg_smul, map_neg, map_smul, hΞ, hF]
    exact (sub_eq_add_neg _ _).symm
  have hu := isUnit_quasiRMatrixOp k C t [i]
  have h1 : Ξ (Ring.inverse (quasiRMatrixOp k C t [i])) * Ξ (quasiRMatrixOp k C t [i]) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  have h2 : Ξ (quasiRMatrixOp k C t [i]) *
      (1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ Φ (comul k C t (E k C t i)))) = 1 := by
    rw [hΘ, sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hN,
      smul_zero, add_zero]
    abel
  refine ⟨?_, fun a => ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
    (![1, -1] a.1 * (![1, -1] a.2.1 + ![1, -1] a.2.2))) : k⟦X⟧ˣ) : k⟦X⟧), ?_, ?_, ?_⟩
  · rw [left_inv_eq_right_inv h1 h2, hσE]
    simp [Matrix.add_apply, Matrix.smul_apply]
  · rw [cartan_rankOne k C t i, map_exp_smul_tmul_H_H_mixed ρ Φ Ξ i hH hΦ hΞ]
  · have h0 : (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
        ((![1, -1] : Fin 2 → k⟦X⟧) 0 *
          ((![1, -1] : Fin 2 → k⟦X⟧) 1 + (![1, -1] : Fin 2 → k⟦X⟧) 0))) = 0 := by
      simp
    have hq : q k (0 : k⟦X⟧) = 1 := by
      ext1
      rw [q_val, mul_zero, exp_subst_zero, Units.val_one]
    dsimp only
    rw [h0, hq, Units.val_one]
  · have h0 : (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
        ((![1, -1] : Fin 2 → k⟦X⟧) 1 *
          ((![1, -1] : Fin 2 → k⟦X⟧) 0 + (![1, -1] : Fin 2 → k⟦X⟧) 0))) =
        -(2 • (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)))) := by
      simp
      ring
    dsimp only
    rw [h0, q_neg_eq, q_nsmul_eq, q_half_sq]

/-- **The order of the two factors of `D Θ⁻¹`.**  In `V ⊗ (V ⊗ V)`, for
`Ξ (a ⊗̂ b) = ρ a ⊗ₖ Φ (Δ b)`, the entry of the R-matrix `D Θ⁻¹` from
(highest) ⊗ (lowest ⊗ highest) to (lowest) ⊗ (highest ⊗ highest) is `v⁻¹ (v - v⁻¹)`,
`v = e^{t h d}`. -/
theorem map_rMatrixOp_mixed (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧)
    (h : IsMixedRep k C t i ρ Φ Ξ) :
    Ξ (rMatrixOp k C t hC [i]) (1, (0, 0)) (0, (1, 0)) =
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
        (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  obtain ⟨h1, D, hD, -, hD1⟩ := map_inverse_quasiRMatrixOp_cartan_mixed k C t i ρ Φ Ξ h
  rw [rMatrixOp, coe_diagonalPart, map_mul, hD, Matrix.diagonal_mul, h1, hD1]

/-- In the other order the entry is `v - v⁻¹`: the two factors do not commute, and `Θ⁻¹ D` is
not `D Θ⁻¹`. -/
theorem map_inverse_quasiRMatrixOp_mul_cartan_mixed (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧)
    (h : IsMixedRep k C t i ρ Φ Ξ) :
    Ξ (Ring.inverse (quasiRMatrixOp k C t [i]) * rMatrix.cartan k C t t) (1, (0, 0))
        (0, (1, 0)) =
      ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  obtain ⟨h1, D, hD, hD0, -⟩ := map_inverse_quasiRMatrixOp_cartan_mixed k C t i ρ Φ Ξ h
  rw [map_mul, hD, Matrix.mul_diagonal, h1, hD0, mul_one]

/-- Such `ρ`, `Φ` and `Ξ` exist in rank one. -/
theorem exists_map_rMatrixOp_mixed (hC : C.IsFiniteType) (i : I) :
    ∃ (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
      (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
        Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧),
      IsMixedRep k C t i ρ Φ Ξ ∧
      Ξ (rMatrixOp k C t hC [i]) (1, (0, 0)) (0, (1, 0)) =
        (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
          (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  have h : IsMixedRep k C t i (rankOneRep k C t)
      (Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t))
      (Hadic.tensorRep k (rankOneRep k C t)
        ((Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)).comp (comul k C t))) :=
    ⟨⟨rankOneRep_E k C t i, rankOneRep_F k C t i, rankOneRep_H k C t i,
      Hadic.tensorRep_tmul k _ _⟩, Hadic.tensorRep_tmul k _ _⟩
  exact ⟨_, _, _, h, map_rMatrixOp_mixed k C t hC i _ _ _ h⟩

end OpMixed

section OpMixedNumeric

/-- At `t = 1` over `ℚ`, in rank one with symmetrizer `d`: that entry of `D Θ⁻¹` in
`V ⊗ (V ⊗ V)` is `v⁻¹ (v - v⁻¹) = 2 d h - 2 d² h² + ⋯`, `v = e^{d h}`; for the product `Θ⁻¹ D` in
the other order the coefficient of `h²` is `0`. -/
theorem coeff_two_map_rMatrixOp_mixed (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (Ξ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℚ⟦X⟧)
    (h : IsMixedRep ℚ C 1 () ρ Φ Ξ) :
    coeff 2 (Ξ (rMatrixOp ℚ C 1 hC [()]) (1, (0, 0)) (0, (1, 0))) =
      -(2 * (C.d () : ℚ) ^ 2) := by
  have h := map_rMatrixOp_mixed ℚ C 1 hC () ρ Φ Ξ h
  have hxy : ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 :=
    Units.mul_inv _
  have key : (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
      (((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) =
      1 - (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2 := by
    linear_combination hxy
  rw [h, key, map_sub, coeff_q_one_pow_inv_pow, coeff_one]
  norm_num [Nat.factorial]
  ring

end OpMixedNumeric

section TensorSquare

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The term of second order of the quasi-R-matrix.**  Let `ρ` be a representation on
`k⟦X⟧²` with the standard matrices of `E`, `F`, `H`, let `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`, so that
`x ↦ Φ (Δ x)` is the tensor square of `ρ`, in which `E² ≠ 0`, and let
`Ψ (a ⊗̂ b) = Φ (Δ a) ⊗ₖ Φ (Δ b)`.  The entry of `Ψ Θ` from (lowest) ⊗ (highest) to
(highest) ⊗ (lowest) is `v⁻¹ (v - v⁻¹)² (v + v⁻¹)`: the coefficient `v^{-1} (v - v⁻¹)²` of
`F^{(2)} ⊗̂ E²` in `Θ` times the entry `v + v⁻¹` of `E²`. -/
theorem map_quasiRMatrixOp_tensorSq (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ψ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) k⟦X⟧)
    (h : IsTensorSqRep k C t i ρ Φ Ψ) :
    Ψ (quasiRMatrixOp k C t [i]) ((1, 1), (0, 0)) ((0, 0), (1, 1)) =
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
          (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 *
        (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  obtain ⟨⟨hE, hF, hH, hΦ⟩, hΨ⟩ := h
  have c2 : Nat.choose 2 2 = 1 := rfl
  rw [map_tensorSq_apply ρ Φ Ψ i hE hF hH hΦ hΨ _ (hasSum_quasiRMatrixOp_singleton k C t i), c2,
    Nat.cast_one, zpow_neg_one, neg_one_sq, one_mul]

/-- Such `ρ`, `Φ` and `Ψ` exist in rank one. -/
theorem exists_map_quasiRMatrixOp_tensorSq [Subsingleton I] (i : I) :
    ∃ (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
      (Ψ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
        Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) k⟦X⟧),
      IsTensorSqRep k C t i ρ Φ Ψ ∧
      Ψ (quasiRMatrixOp k C t [i]) ((1, 1), (0, 0)) ((0, 0), (1, 1)) =
        (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
            (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 *
          (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  have h : IsTensorSqRep k C t i (rankOneRep k C t)
      (Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t))
      (Hadic.tensorRep k
        ((Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)).comp (comul k C t))
        ((Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)).comp (comul k C t))) :=
    ⟨⟨rankOneRep_E k C t i, rankOneRep_F k C t i, rankOneRep_H k C t i,
      Hadic.tensorRep_tmul k _ _⟩, Hadic.tensorRep_tmul k _ _⟩
  exact ⟨_, _, _, h, map_quasiRMatrixOp_tensorSq k C t i _ _ _ h⟩

/-- **The term of second order of the root part `R̃`.**  With `ρ`, `Φ` and `Ψ` as in
`map_quasiRMatrixOp_tensorSq`, the entry of `Ψ R̃` from (highest) ⊗ (lowest) to
(lowest) ⊗ (highest) is `p (p - p⁻¹)² (p + p⁻¹)`, `p = e^{-t h d}`: the coefficient
`(p - p⁻¹)² / (1 + p⁻²)` of `E² ⊗̂ F²` in the `q`-exponential at the base `p⁻²` times the entries
`p + p⁻¹` of `E²` and of `F²`. -/
theorem map_quasi_tensorSq (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (Ψ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) k⟦X⟧)
    (h : IsTensorSqRep k C t i ρ Φ Ψ) :
    Ψ (rMatrix.quasi k C t [i]) ((0, 0), (1, 1)) ((1, 1), (0, 0)) =
      ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) *
          (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 *
        (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  obtain ⟨⟨hE, hF, hH, hΦ⟩, hΨ⟩ := h
  have hv : q k t ^ C.d i = (q k (-t) ^ C.d i)⁻¹ := by
    rw [q_neg_eq, inv_pow, inv_inv]
  have hb : (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) =
      (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [← Units.val_mul, ← sq, ← zpow_natCast, ← inv_zpow', inv_zpow]
    rfl
  have hxy : ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) * (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 :=
    Units.mul_inv _
  have h1 : (1 + (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)) *
      ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) =
      ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [hb]
    linear_combination (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * hxy
  have hu : IsUnit (1 + (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)) := by
    have h2 : (1 + (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)) =
        (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
          (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
      rw [← h1, mul_assoc, hxy, mul_one]
    rw [h2]
    exact (isUnit_q_pow_add_inv k (-t) (C.d i)).mul (Units.isUnit _)
  rw [quasi_singleton, map_qExp_tensorSq_apply ρ Φ Ψ i hE hF hH hΦ hΨ _ hu
    (exists_q_pow_sub_inv_eq k (-t) (C.d i)), hv, inv_inv, ← h1,
    add_comm ((((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)), ← h1]
  have h3 := Ring.inverse_mul_cancel _ hu
  linear_combination ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) *
    (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 *
    ((1 + (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)) *
      ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧)) * h3

end TensorSquare

section TensorSquareNumeric

/-- At `t = 1`, over `ℚ`, in rank one with symmetrizer `d`: that entry of the quasi-R-matrix
in the tensor square of the vector representation is
`v⁻¹ (v - v⁻¹)² (v + v⁻¹) = 8 d² h² - 8 d³ h³ + ⋯`, `v = e^{d h}`; the coefficient of `h³` comes
from the factor `v^{-n (n - 1)/2}` at `n = 2`. -/
theorem coeff_three_map_quasiRMatrixOp_tensorSq (C : CartanDatum Unit)
    (ρ : UhB ℚ C 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (Ψ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℚ⟦X⟧)
    (h : IsTensorSqRep ℚ C 1 () ρ Φ Ψ) :
    coeff 3 (Ψ (quasiRMatrixOp ℚ C 1 [()]) ((1, 1), (0, 0)) ((0, 0), (1, 1))) =
      -(8 * (C.d () : ℚ) ^ 3) := by
  rw [map_quasiRMatrixOp_tensorSq ℚ C 1 () ρ Φ Ψ h]
  have hxy : ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 :=
    Units.mul_inv _
  have key : (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
        (((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) ^ 2 *
      (((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) + (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) =
      ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2 - 1 -
        (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2 +
        (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 4 := by
    linear_combination (((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2 -
      ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - 1 -
      (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2) * hxy
  rw [key, map_add, map_sub, map_sub, coeff_q_one_pow_pow, coeff_q_one_pow_inv_pow,
    coeff_q_one_pow_inv_pow, coeff_one]
  norm_num [Nat.factorial]
  ring

/-- In Lyubashenko's normalisation `t = -1`, over `ℚ`, in rank one with symmetrizer `d`: that
entry of the root part `R̃` in the tensor square of the vector representation is
`q (q - q⁻¹)² (q + q⁻¹) = 8 d² h² + 8 d³ h³ + ⋯`, `q = e^{d h}`; the coefficient of `h³` comes
from the base `q⁻²` of the `q`-exponential, and is `-8 d³` for the base `q²`. -/
theorem coeff_three_map_quasi_tensorSq (C : CartanDatum Unit)
    (ρ : UhB ℚ C (-1) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (-1)) (UhB ℚ C (-1)) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (Ψ : Hadic.completedTensor ℚ (UhB ℚ C (-1)) (UhB ℚ C (-1)) →ₐ[ℚ⟦X⟧]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℚ⟦X⟧)
    (h : IsTensorSqRep ℚ C (-1) () ρ Φ Ψ) :
    coeff 3 (Ψ (rMatrix.quasi ℚ C (-1) [()]) ((0, 0), (1, 1)) ((1, 1), (0, 0))) =
      8 * (C.d () : ℚ) ^ 3 := by
  rw [map_quasi_tensorSq ℚ C (-1) () ρ Φ Ψ h, neg_neg]
  have hxy : ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 :=
    Units.mul_inv _
  have key : ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
        (((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) ^ 2 *
      (((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) + (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) =
      ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 4 - ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2 - 1 +
        (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2 := by
    linear_combination (-((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2 -
      ((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - 1 +
      (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2) * hxy
  rw [key, map_add, map_sub, map_sub, coeff_q_one_pow_pow, coeff_q_one_pow_pow,
    coeff_q_one_pow_inv_pow, coeff_one]
  norm_num [Nat.factorial]
  ring

end TensorSquareNumeric

section RankTwo

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- Type `A₂`: along the word `[i, j, i]` with `a_ij = a_ji = -1` the factor `R̃` is the product
of three `q`-exponentials, in this order: at `E_i ⊗̂ F_i`, at the root vectors
`(E_i E_j - p_i⁻¹ E_j E_i) ⊗̂ (F_j F_i - p_i F_i F_j)` of `α_i + α_j`, and at `E_j ⊗̂ F_j`, the
third root vectors being `T_i T_j (E_i) = E_j` and `T_i T_j (F_i) = F_j`; here `p = e^{-t h}`,
`p_i = p ^ d_i`. -/
theorem quasi_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    rMatrix.quasi k C t [i, j, i] =
      Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (E k C t i) (F k C t i)) *
        (Hadic.qExp k (((q k (-t) ^ C.d j) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-t) ^ C.d j : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k
              (E k C t i * E k C t j -
                (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • (E k C t j * E k C t i))
              (F k C t j * F k C t i -
                ((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) • (F k C t i * F k C t j))) *
        Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (E k C t j) (F k C t j))) := by
  have h0 : rMatrix.quasi k C t [i, j, i] =
      Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k
            (rootVectorE (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] ⟨0, Nat.succ_pos _⟩)
            (rootVectorF (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] ⟨0, Nat.succ_pos _⟩)) *
      (Hadic.qExp k (((q k (-t) ^ C.d j) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d j : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k
            (rootVectorE (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (1 : Fin 3))
            (rootVectorF (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (1 : Fin 3))) *
      (Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k
            (rootVectorE (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (2 : Fin 3))
            (rootVectorF (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (2 : Fin 3))) * 1)) :=
    rfl
  rw [h0, mul_one, rootVectorE_cons_zero, rootVectorF_cons_zero,
    rootVectorE_triple_one_of_cartan_eq_neg_one _ _ _ _ _ hij h,
    rootVectorF_triple_one_of_cartan_eq_neg_one _ _ _ _ _ hij h,
    rootVectorE_triple k C t hij h h', rootVectorF_triple k C t hij h h']

end RankTwo

section Order

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- Along the word `[i, i]`, which is not reduced, the factor `R̃` is the product of two
`q`-exponentials in this order: first at `E_i ⊗̂ F_i`, then at the second root vectors
`T_i (E_i) ⊗̂ T_i (F_i) = (-F_i K_i⁻¹) ⊗̂ (-K_i E_i)`; here `p = e^{-t h}`, `p_i = p ^ d_i` and
`K_i⁻¹` stands in the place of `K_i` in the braid operators. -/
theorem quasi_pair_self (i : I) :
    rMatrix.quasi k C t [i, i] =
      Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (E k C t i) (F k C t i)) *
        Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (-(F k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)))
              (-((K k C t i : UhB k C t) * E k C t i))) := by
  have h : rMatrix.quasi k C t [i, i] =
      Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k
            (rootVectorE (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, i] ⟨0, Nat.succ_pos _⟩)
            (rootVectorF (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, i] ⟨0, Nat.succ_pos _⟩)) *
        (Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k
              (rootVectorE (q k (-t)) C (E k C t) (F k C t)
                (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
                (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, i] (1 : Fin 2))
              (rootVectorF (q k (-t)) C (E k C t) (F k C t)
                (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
                (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i, i] (1 : Fin 2))) * 1) :=
    rfl
  rw [h, mul_one, rootVectorE_cons_zero, rootVectorF_cons_zero, rootVectorE_pair_self,
    rootVectorF_pair_self]

variable (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)

/-- **The order of the product.**  In the vector representation, with `ρ` and `Φ` as in
`map_rMatrix_vector`, the factor `R̃` along the word `[i, i]` is the product
`(1 + c • E ⊗ F) (1 + c • F ⊗ E)`, `c = p_i - p_i⁻¹`, in this order: the second root vectors
`-F_i K_i⁻¹` and `-K_i E_i` act by `-p_i F` and `-p_i⁻¹ E`. -/
theorem map_quasi_pair_self (i : I)
    (h : IsVectorRep k C t i ρ Φ) :
    Φ (rMatrix.quasi k C t [i, i]) =
      (1 + (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) *
        (1 + (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) := by
  obtain ⟨hE, hF, hH, hΦ⟩ := h
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq k (-t) (C.d i)
  have hK : ∀ x y : k⟦X⟧, x * y = 1 →
      (-((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![x, 0; 0, y])) ⊗ₖ
        (-(!![y, 0; 0, x] * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := fun x y hxy => by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp [hxy]
  have hsq : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) ^ 2 = 0 := by
    rw [pow_two, ← Matrix.mul_kronecker_mul]
    have h0 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![0, 0; 1, 0] = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [h0, Matrix.zero_kronecker]
  rw [quasi_pair_self, map_mul, map_qExp_smul_tmul_E_F ρ Φ hΦ i hE hF _ ⟨c', hc'⟩]
  congr 1
  rw [hc', Hadic.map_qExp_of_sq_eq_zero k Φ _ ⟨c' • Hadic.tmul k _ _, by rw [mul_smul]⟩
      (by
        rw [map_smul, hΦ, map_neg, map_neg, map_mul, map_mul, hE, hF,
          map_K_of_map_H k C t ρ i hH, map_K_inv_of_map_H k C t ρ i hH,
          hK _ _ (Units.inv_mul _), smul_pow, hsq, smul_zero]),
    map_smul, hΦ, map_neg, map_neg, map_mul, map_mul, hE, hF, map_K_of_map_H k C t ρ i hH,
    map_K_inv_of_map_H k C t ρ i hH, hK _ _ (Units.inv_mul _)]

/-- **The order of the product, in two entries.**  In the vector representation the image of
the factor `R̃` along the word `[i, i]` has the diagonal entry `1 + (p_i - p_i⁻¹)²` at the
basis vector (highest) ⊗ (lowest) and the diagonal entry `1` at (lowest) ⊗ (highest); the
product of the two `q`-exponentials in the other order has these two entries exchanged. -/
theorem map_quasi_pair_self_apply (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrix.quasi k C t [i, i]) (0, 1) (0, 1) =
        1 + (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 ∧
      Φ (rMatrix.quasi k C t [i, i]) (1, 0) (1, 0) = 1 := by
  rw [map_quasi_pair_self k C t ρ Φ i ⟨hE, hF, hH, hΦ⟩]
  constructor
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    ring
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

end Order

section OrderNumeric

/-- In Lyubashenko's normalisation `t = -1`, over `ℚ`, in rank one with symmetrizer `d`: in the
vector representation the factor `R̃` along the word `[i, i]` has the coefficient `4 d²` of `h²`
in its diagonal entry at (highest) ⊗ (lowest) and the coefficient `0` in its diagonal entry at
(lowest) ⊗ (highest).  For the product of the `q`-exponentials from the last position of the
word to the first the two values are exchanged. -/
theorem coeff_two_map_quasi_pair_self (C : CartanDatum Unit)
    (ρ : UhB ℚ C (-1) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C (-1)) (UhB ℚ C (-1)) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C (-1) ()) = !![0, 1; 0, 0]) (hF : ρ (F ℚ C (-1) ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C (-1) ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 2 (Φ (rMatrix.quasi ℚ C (-1) [(), ()]) (0, 1) (0, 1)) = 4 * (C.d () : ℚ) ^ 2 ∧
      coeff 2 (Φ (rMatrix.quasi ℚ C (-1) [(), ()]) (1, 0) (1, 0)) = 0 := by
  obtain ⟨h1, h2⟩ := map_quasi_pair_self_apply ℚ C (-1) ρ Φ () hE hF hH hΦ
  rw [h1, h2, neg_neg]
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq ℚ (1 : ℚ⟦X⟧) (C.d ())
  have h3 := coeff_one_q_pow_sub_inv ℚ (1 : ℚ⟦X⟧) (C.d ())
  rw [hc', coeff_succ_X_mul, map_one, mul_one] at h3
  refine ⟨?_, by simp⟩
  rw [hc', mul_pow, map_add, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, h3]
  simp
  ring

end OrderNumeric

section OpOrder

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- Along the word `[i, i]`, which is not reduced, the second root vectors are
`T_i (E_i) = -F_i K_i` and `T_i (F_i) = -K_i⁻¹ E_i`, and in the term of the quasi-R-matrix at
the family `n` the factors of the second position stand to the left of those of the first, in
both tensor factors. -/
theorem term_pair_self (i : I) (n : Fin 2 → ℕ) :
    quasiRMatrixOp.term k C t [i, i] n =
      Hadic.tmul k
        ((((-1) ^ n 1 * (((q k t ^ C.d i) ^ (-((n 1).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i)
              (-((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)) (n 1)) *
          (((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0)))
        ((((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 1) •
            (-(F k C t i * (K k C t i : UhB k C t))) ^ n 1) *
          (((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0) •
            E k C t i ^ n 0)) := by
  have h : quasiRMatrixOp.term k C t [i, i] n =
      Hadic.tmul k
        ((((-1) ^ n 1 * (((q k t ^ C.d i) ^ (-((n 1).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i)
              (rootVectorF (q k t) C (E k C t) (F k C t)
                (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
                (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, i] (1 : Fin 2)) (n 1)) *
          ((((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i)
              (rootVectorF (q k t) C (E k C t) (F k C t)
                (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
                (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, i]
                ⟨0, Nat.succ_pos _⟩) (n 0)) * 1))
        ((((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 1) •
            rootVectorE (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, i] (1 : Fin 2) ^ n 1) *
          ((((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0) •
            rootVectorE (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, i]
              ⟨0, Nat.succ_pos _⟩ ^ n 0) * 1)) := rfl
  rw [h, mul_one, mul_one, rootVectorE_cons_zero, rootVectorF_cons_zero, rootVectorE_pair_self,
    rootVectorF_pair_self]

/-- The four terms of the quasi-R-matrix along `[i, i]` in a representation where the root
vectors of the two positions act by `Q`, `P` (the `F`'s, up to the scalars `1` and `-y`) and by
`P`, `Q` (the `E`'s, up to `1` and `-x`), `x y = 1`, add up to the product
`(1 - c • P ⊗ Q) (1 - c • Q ⊗ P)`. -/
theorem sum_kronecker_pair_self {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (x y c : R) (P Q : Matrix n n R) (h : x * y = 1) :
    (1 : Matrix n n R) ⊗ₖ (1 : Matrix n n R) + ((-1 : R) • -y • P) ⊗ₖ (c • -x • Q) +
        (((-1 : R) • Q) ⊗ₖ (c • P) +
          (((-1 : R) • -y • P) * ((-1 : R) • Q)) ⊗ₖ ((c • -x • Q) * (c • P))) =
      (1 - c • (P ⊗ₖ Q)) * (1 - c • (Q ⊗ₖ P)) := by
  simp only [Matrix.one_kronecker_one, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_one, one_mul,
    ← Matrix.mul_kronecker_mul]
  match_scalars
  · rfl
  · linear_combination (-c) * h
  · ring
  · linear_combination c ^ 2 * h

variable (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)

/-- **The order of the product in `Θ`.**  In the vector representation, with `ρ` and `Φ` as in
`map_rMatrixOp_vector`, the quasi-R-matrix along the word `[i, i]` is the product
`(1 - c • E ⊗ F) (1 - c • F ⊗ E)`, `c = v_i - v_i⁻¹`: the factor `1 - c • F ⊗ E` of the first
position stands on the right, and the second root vectors `-K_i⁻¹ E_i` and `-F_i K_i` act by
`-v_i⁻¹ E` and `-v_i F`. -/
theorem map_quasiRMatrixOp_pair_self (i : I)
    (h : IsVectorRep k C t i ρ Φ) :
    Φ (quasiRMatrixOp k C t [i, i]) =
      (1 - (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) *
        (1 - (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) := by
  obtain ⟨hE, hF, hH, hΦ⟩ := h
  have hxy : ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) * (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 :=
    Units.mul_inv _
  have hE2 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two]
  have hF2 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two]
  -- the second root vectors in the representation
  have hE1 : ρ (-(F k C t i * (K k C t i : UhB k C t))) =
      (-((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧)) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
    rw [map_neg, map_mul, hF, map_K_of_map_H k C t ρ i hH]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hF1 : ρ (-((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)) =
      (-(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
    rw [map_neg, map_mul, hE, map_K_inv_of_map_H k C t ρ i hH]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  -- the image of the term at the family `(a, b)`
  have hterm : ∀ a b : ℕ, Φ (quasiRMatrixOp.term k C t [i, i] ((finTwoArrowEquiv ℕ).symm (a, b))) =
      ((((-1) ^ b * (((q k t ^ C.d i) ^ (-(b.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i)
              ((-(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
                (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) b) *
          (((-1) ^ a * (((q k t ^ C.d i) ^ (-(a.choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i) (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) a)) ⊗ₖ
        ((((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ b) •
            ((-((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧)) •
              (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) ^ b) *
          (((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ a) •
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ a)) := fun a b => by
    rw [term_pair_self, hΦ, map_mul, map_mul, map_smul, map_smul, map_smul, map_smul,
      map_dividedPower_of_commRing ρ, map_dividedPower_of_commRing ρ, map_pow, map_pow, hE1, hF1,
      hE, hF]
    rfl
  have hsum := ((hasSum_quasiRMatrixOp k C t [i, i]).comp_equiv k (finTwoArrowEquiv ℕ).symm).map k
    Φ.toLinearMap
  have hzero : ∀ p : ℕ × ℕ, p ∉ Finset.range 2 ×ˢ Finset.range 2 →
      Φ.toLinearMap ((quasiRMatrixOp.term k C t [i, i] ∘ (finTwoArrowEquiv ℕ).symm) p) = 0 := by
    rintro ⟨a, b⟩ hp
    rw [AlgHom.toLinearMap_apply, Function.comp_apply, hterm]
    have hab : 2 ≤ a ∨ 2 ≤ b := by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      exact hp
    rcases hab with h | h
    · rw [pow_eq_zero_of_le h hE2, smul_zero, mul_zero, Matrix.kronecker_zero]
    · rw [smul_pow, pow_eq_zero_of_le h hF2, smul_zero, smul_zero, zero_mul,
        Matrix.kronecker_zero]
  have hΘ := hsum.unique k (Hadic.hasSum_of_eq_zero k (Finset.range 2 ×ˢ Finset.range 2) hzero)
  rw [AlgHom.toLinearMap_apply] at hΘ
  have c0 : Nat.choose 0 2 = 0 := rfl
  have c1 : Nat.choose 1 2 = 0 := rfl
  rw [hΘ, Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [AlgHom.toLinearMap_apply, Function.comp_apply, hterm, dividedPower_zero,
    dividedPower_one, pow_zero, pow_one, c0, c1, Nat.cast_zero, neg_zero, zpow_zero,
    Units.val_one, mul_one, one_smul, one_mul]
  exact sum_kronecker_pair_self _ _ _ _ _ hxy

/-- **The order of the product in `Θ`, in two entries.**  In the vector representation the
image of the quasi-R-matrix along the word `[i, i]` has the diagonal entry `1 + (v_i - v_i⁻¹)²`
at the basis vector (highest) ⊗ (lowest) and the diagonal entry `1` at (lowest) ⊗ (highest);
for the products `F_n`, `E_n` taken from the first position of the word to the last the two
entries are exchanged. -/
theorem map_quasiRMatrixOp_pair_self_apply (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (quasiRMatrixOp k C t [i, i]) (0, 1) (0, 1) =
        1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 ∧
      Φ (quasiRMatrixOp k C t [i, i]) (1, 0) (1, 0) = 1 := by
  rw [map_quasiRMatrixOp_pair_self k C t ρ Φ i ⟨hE, hF, hH, hΦ⟩]
  constructor
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    ring
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

end OpOrder

section OpOrderNumeric

/-- At `t = 1`, over `ℚ`, in rank one with symmetrizer `d`: in the vector representation the
quasi-R-matrix `Θ` along the word `[i, i]` has the coefficient `4 d²` of `h²` in its diagonal
entry at (highest) ⊗ (lowest) and the coefficient `0` in its diagonal entry at
(lowest) ⊗ (highest).  For the products `F_n` and `E_n` taken from the first position of the
word to the last the two values are exchanged. -/
theorem coeff_two_map_quasiRMatrixOp_pair_self (C : CartanDatum Unit)
    (ρ : UhB ℚ C 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ C 1 ()) = !![0, 1; 0, 0]) (hF : ρ (F ℚ C 1 ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 2 (Φ (quasiRMatrixOp ℚ C 1 [(), ()]) (0, 1) (0, 1)) = 4 * (C.d () : ℚ) ^ 2 ∧
      coeff 2 (Φ (quasiRMatrixOp ℚ C 1 [(), ()]) (1, 0) (1, 0)) = 0 := by
  obtain ⟨h1, h2⟩ := map_quasiRMatrixOp_pair_self_apply ℚ C 1 ρ Φ () hE hF hH hΦ
  rw [h1, h2]
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq ℚ (1 : ℚ⟦X⟧) (C.d ())
  have h3 := coeff_one_q_pow_sub_inv ℚ (1 : ℚ⟦X⟧) (C.d ())
  rw [hc', coeff_succ_X_mul, map_one, mul_one] at h3
  refine ⟨?_, by simp⟩
  rw [hc', mul_pow, map_add, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, h3]
  simp
  ring

end OpOrderNumeric

section CartanPart

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The Cartan part is fixed by the flip of the two tensor factors: `D₂₁ = D`. -/
theorem completedTensorComm_cartan_eq (s : k⟦X⟧) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix.cartan k C t s) =
      rMatrix.cartan k C t s :=
  completedTensorComm_cartan k C t s

/-- The Cartan part is invertible. -/
theorem isUnit_cartan_eq (s : k⟦X⟧) : IsUnit (rMatrix.cartan k C t s) :=
  isUnit_cartan k C t s

/-- In finite type the matrix `(c_ij)` is the inverse of `(d_i a_ij)`:
`∑_i d_i c_ij a_il = δ_jl`. -/
theorem sum_invPairing_mul_cartan_eq (hC : C.IsFiniteType) (j l : I) :
    ∑ i, (C.d i : ℚ) * rMatrix.invPairing C i j * (C.cartan i l : ℚ) =
      if j = l then 1 else 0 :=
  rMatrix.sum_invPairing_mul_cartan hC.isUnit_det_pairing j l

/-- **Proposition 4.1.2 of Lyubashenko's paper, first tensor factor**, in finite type of every
rank: the Cartan part at `s = -t` satisfies `R̊ (E_l ⊗̂ 1) = (E_l ⊗̂ K_l⁻¹) R̊` and
`R̊ (F_l ⊗̂ 1) = (F_l ⊗̂ K_l) R̊`; at `t = -1` the elements `K_l⁻¹` are the `K_l` of the paper. -/
theorem cartan_mul_tmul_generator_one (hC : C.IsFiniteType) (l : I) :
    rMatrix.cartan k C t (-t) * Hadic.tmul k (E k C t l) 1 =
        Hadic.tmul k (E k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
          rMatrix.cartan k C t (-t) ∧
      rMatrix.cartan k C t (-t) * Hadic.tmul k (F k C t l) 1 =
        Hadic.tmul k (F k C t l) (K k C t l : UhB k C t) * rMatrix.cartan k C t (-t) :=
  ⟨cartan_mul_tmul_E_one k t hC.isUnit_det_pairing l,
    cartan_mul_tmul_F_one k t hC.isUnit_det_pairing l⟩

/-- **Proposition 4.1.2 of Lyubashenko's paper, second tensor factor**, in finite type of every
rank: `R̊ (1 ⊗̂ E_l) = (K_l⁻¹ ⊗̂ E_l) R̊` and `R̊ (1 ⊗̂ F_l) = (K_l ⊗̂ F_l) R̊`. -/
theorem cartan_mul_tmul_one_generator (hC : C.IsFiniteType) (l : I) :
    rMatrix.cartan k C t (-t) * Hadic.tmul k 1 (E k C t l) =
        Hadic.tmul k (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t l) *
          rMatrix.cartan k C t (-t) ∧
      rMatrix.cartan k C t (-t) * Hadic.tmul k 1 (F k C t l) =
        Hadic.tmul k (K k C t l : UhB k C t) (F k C t l) * rMatrix.cartan k C t (-t) :=
  ⟨cartan_mul_tmul_one_E k t hC.isUnit_det_pairing l,
    cartan_mul_tmul_one_F k t hC.isUnit_det_pairing l⟩

/-- The Cartan part satisfies `(Δ ⊗̂ id) D = D₁₃ D₂₃` and `(id ⊗̂ Δ) D = D₁₃ D₁₂`. -/
theorem isBicharacter_cartan_eq (s : k⟦X⟧) :
    Hadic.IsBicharacter k (comul k C t) (rMatrix.cartan k C t s) :=
  isBicharacter_cartan k C t s

end CartanPart

section CartanRankTwo

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- Type `B₂`, with Cartan matrix rows `(2, -2)`, `(-1, 2)` and symmetrizers `(1, 2)`: the
matrix `(d_i a_ij)` has the rows `(2, -2)`, `(-2, 4)`, and its inverse `(c_ij)` the rows
`(1, 1/2)`, `(1/2, 1/2)`. -/
theorem invPairing_typeB2 :
    rMatrix.invPairing CartanDatum.typeB2 = !![1, 1 / 2; 1 / 2, 1 / 2] := by
  have hP : (Matrix.of fun i j => (CartanDatum.typeB2.pairing i j : ℚ)) = !![2, -2; -2, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [CartanDatum.pairing, CartanDatum.typeB2, CartanMatrix.B]
  rw [rMatrix.invPairing, hP]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Cartan part in type `B₂`.**  With symmetrizers `(1, 2)` the matrix `(d_i c_ij d_j)`
has the rows `(1, 1)`, `(1, 2)`, so the Cartan part is
`exp (s h (H_0 ⊗̂ H_0 + H_0 ⊗̂ H_1 + H_1 ⊗̂ H_0 + 2 H_1 ⊗̂ H_1))`; the matrix `(d_i² c_ij)`
would have the rows `(1, 1/2)`, `(2, 2)`, and `(c_ij)` itself the rows `(1, 1/2)`, `(1/2, 1/2)`. -/
theorem cartan_typeB2 (s : k⟦X⟧) :
    rMatrix.cartan k CartanDatum.typeB2 t s =
      Hadic.exp k ((X * s : k⟦X⟧) •
        (Hadic.tmul k (H k CartanDatum.typeB2 t 0) (H k CartanDatum.typeB2 t 0) +
          Hadic.tmul k (H k CartanDatum.typeB2 t 0) (H k CartanDatum.typeB2 t 1) +
          (Hadic.tmul k (H k CartanDatum.typeB2 t 1) (H k CartanDatum.typeB2 t 0) +
            (2 : k⟦X⟧) •
              Hadic.tmul k (H k CartanDatum.typeB2 t 1) (H k CartanDatum.typeB2 t 1)))) := by
  have h00 : ((CartanDatum.typeB2.d 0 : ℚ) * rMatrix.invPairing CartanDatum.typeB2 0 0 *
      CartanDatum.typeB2.d 0) = 1 := by
    rw [invPairing_typeB2]
    norm_num [CartanDatum.typeB2]
  have h01 : ((CartanDatum.typeB2.d 0 : ℚ) * rMatrix.invPairing CartanDatum.typeB2 0 1 *
      CartanDatum.typeB2.d 1) = 1 := by
    rw [invPairing_typeB2]
    norm_num [CartanDatum.typeB2]
  have h10 : ((CartanDatum.typeB2.d 1 : ℚ) * rMatrix.invPairing CartanDatum.typeB2 1 0 *
      CartanDatum.typeB2.d 0) = 1 := by
    rw [invPairing_typeB2]
    norm_num [CartanDatum.typeB2]
  have h11 : ((CartanDatum.typeB2.d 1 : ℚ) * rMatrix.invPairing CartanDatum.typeB2 1 1 *
      CartanDatum.typeB2.d 1) = 2 := by
    rw [invPairing_typeB2]
    norm_num [CartanDatum.typeB2]
  unfold rMatrix.cartan
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  rw [h00]
  rw [h01, h10, h11]
  rw [map_one, map_one, map_ofNat, map_ofNat]
  simp only [one_smul]

/-- Type `G₂`, with Cartan matrix rows `(2, -3)`, `(-1, 2)` and symmetrizers `(1, 3)`: the
matrix `(d_i a_ij)` has the rows `(2, -3)`, `(-3, 6)`, and its inverse `(c_ij)` the rows
`(2, 1)`, `(1, 2/3)`. -/
theorem invPairing_typeG2 :
    rMatrix.invPairing CartanDatum.typeG2 = !![2, 1; 1, 2 / 3] := by
  have hP : (Matrix.of fun i j => (CartanDatum.typeG2.pairing i j : ℚ)) = !![2, -3; -3, 6] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [CartanDatum.pairing, CartanDatum.typeG2, CartanMatrix.G₂]
  rw [rMatrix.invPairing, hP]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Cartan part in type `G₂`.**  With symmetrizers `(1, 3)` the matrix `(d_i c_ij d_j)`
has the rows `(2, 3)`, `(3, 6)`, so the Cartan part is
`exp (s h (2 H_0 ⊗̂ H_0 + 3 H_0 ⊗̂ H_1 + 3 H_1 ⊗̂ H_0 + 6 H_1 ⊗̂ H_1))`. -/
theorem cartan_typeG2 (s : k⟦X⟧) :
    rMatrix.cartan k CartanDatum.typeG2 t s =
      Hadic.exp k ((X * s : k⟦X⟧) •
        ((2 : k⟦X⟧) • Hadic.tmul k (H k CartanDatum.typeG2 t 0) (H k CartanDatum.typeG2 t 0) +
          (3 : k⟦X⟧) • Hadic.tmul k (H k CartanDatum.typeG2 t 0) (H k CartanDatum.typeG2 t 1) +
          ((3 : k⟦X⟧) • Hadic.tmul k (H k CartanDatum.typeG2 t 1) (H k CartanDatum.typeG2 t 0) +
            (6 : k⟦X⟧) •
              Hadic.tmul k (H k CartanDatum.typeG2 t 1) (H k CartanDatum.typeG2 t 1)))) := by
  have h00 : ((CartanDatum.typeG2.d 0 : ℚ) * rMatrix.invPairing CartanDatum.typeG2 0 0 *
      CartanDatum.typeG2.d 0) = 2 := by
    rw [invPairing_typeG2]
    norm_num [CartanDatum.typeG2]
  have h01 : ((CartanDatum.typeG2.d 0 : ℚ) * rMatrix.invPairing CartanDatum.typeG2 0 1 *
      CartanDatum.typeG2.d 1) = 3 := by
    rw [invPairing_typeG2]
    norm_num [CartanDatum.typeG2]
  have h10 : ((CartanDatum.typeG2.d 1 : ℚ) * rMatrix.invPairing CartanDatum.typeG2 1 0 *
      CartanDatum.typeG2.d 0) = 3 := by
    rw [invPairing_typeG2]
    norm_num [CartanDatum.typeG2]
  have h11 : ((CartanDatum.typeG2.d 1 : ℚ) * rMatrix.invPairing CartanDatum.typeG2 1 1 *
      CartanDatum.typeG2.d 1) = 6 := by
    rw [invPairing_typeG2]
    norm_num [CartanDatum.typeG2]
  unfold rMatrix.cartan
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  rw [h00]
  rw [h01, h10, h11]
  have e2 : (PowerSeries.C (algebraMap ℚ k 2) : k⟦X⟧) = 2 := by rw [map_ofNat, map_ofNat]
  have e3 : (PowerSeries.C (algebraMap ℚ k 3) : k⟦X⟧) = 3 := by rw [map_ofNat, map_ofNat]
  have e6 : (PowerSeries.C (algebraMap ℚ k 6) : k⟦X⟧) = 6 := by rw [map_ofNat, map_ofNat]
  simp only [e2, e3, e6]

/-- Type `A₂`, with Cartan matrix rows `(2, -1)`, `(-1, 2)` and symmetrizers `(1, 1)`: the
inverse `(c_ij)` of the Cartan matrix has the rows `(2/3, 1/3)`, `(1/3, 2/3)`. -/
theorem invPairing_typeA_two :
    rMatrix.invPairing (CartanDatum.typeA 2) = !![2 / 3, 1 / 3; 1 / 3, 2 / 3] := by
  have hP : (Matrix.of fun i j => ((CartanDatum.typeA 2).pairing i j : ℚ)) =
      !![2, -1; -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [CartanDatum.pairing, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  rw [rMatrix.invPairing, hP]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Cartan part in type `A₂`**, that of `𝔰𝔩₃`: the exponent is
`s h (2/3 H_0 ⊗̂ H_0 + 1/3 H_0 ⊗̂ H_1 + 1/3 H_1 ⊗̂ H_0 + 2/3 H_1 ⊗̂ H_1)`, with the inverse of
the Cartan matrix, not the Cartan matrix itself. -/
theorem cartan_typeA_two (s : k⟦X⟧) :
    rMatrix.cartan k (CartanDatum.typeA 2) t s =
      Hadic.exp k ((X * s : k⟦X⟧) •
        ((PowerSeries.C (algebraMap ℚ k (2 / 3)) : k⟦X⟧) •
            Hadic.tmul k (H k (CartanDatum.typeA 2) t 0) (H k (CartanDatum.typeA 2) t 0) +
          (PowerSeries.C (algebraMap ℚ k (1 / 3)) : k⟦X⟧) •
            Hadic.tmul k (H k (CartanDatum.typeA 2) t 0) (H k (CartanDatum.typeA 2) t 1) +
          ((PowerSeries.C (algebraMap ℚ k (1 / 3)) : k⟦X⟧) •
              Hadic.tmul k (H k (CartanDatum.typeA 2) t 1) (H k (CartanDatum.typeA 2) t 0) +
            (PowerSeries.C (algebraMap ℚ k (2 / 3)) : k⟦X⟧) •
              Hadic.tmul k (H k (CartanDatum.typeA 2) t 1) (H k (CartanDatum.typeA 2) t 1)))) := by
  have h00 : (((CartanDatum.typeA 2).d 0 : ℚ) * rMatrix.invPairing (CartanDatum.typeA 2) 0 0 *
      (CartanDatum.typeA 2).d 0) = 2 / 3 := by
    rw [invPairing_typeA_two]
    norm_num [CartanDatum.typeA, CartanDatum.ofSymm]
  have h01 : (((CartanDatum.typeA 2).d 0 : ℚ) * rMatrix.invPairing (CartanDatum.typeA 2) 0 1 *
      (CartanDatum.typeA 2).d 1) = 1 / 3 := by
    rw [invPairing_typeA_two]
    norm_num [CartanDatum.typeA, CartanDatum.ofSymm]
  have h10 : (((CartanDatum.typeA 2).d 1 : ℚ) * rMatrix.invPairing (CartanDatum.typeA 2) 1 0 *
      (CartanDatum.typeA 2).d 0) = 1 / 3 := by
    rw [invPairing_typeA_two]
    norm_num [CartanDatum.typeA, CartanDatum.ofSymm]
  have h11 : (((CartanDatum.typeA 2).d 1 : ℚ) * rMatrix.invPairing (CartanDatum.typeA 2) 1 1 *
      (CartanDatum.typeA 2).d 1) = 2 / 3 := by
    rw [invPairing_typeA_two]
    norm_num [CartanDatum.typeA, CartanDatum.ofSymm]
  unfold rMatrix.cartan
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  rw [h00]
  rw [h01, h10, h11]

end CartanRankTwo

section TypeA2

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

variable (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t) (UhB k (CartanDatum.typeA 2) t)
    →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧)

/-- **The root part in the vector representation of `U_h(𝔰𝔩₃)`.**  For every representation
`ρ` on `k⟦X⟧³` with the matrix units `e_(01)`, `e_(12)` for `E_0`, `E_1` and `e_(10)`, `e_(21)`
for `F_0`, `F_1`, and every algebra map `Φ` on the completed tensor square with
`Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`, the root part along the reduced word `[0, 1, 0]` of the longest
element is `1 + (p - p⁻¹) (e_(01) ⊗ e_(10) + e_(02) ⊗ e_(20) + e_(12) ⊗ e_(21))`, `p = e^{-t h}`:
the root vectors of `α_0 + α_1` are `E_0 E_1 - p⁻¹ E_1 E_0` and `F_1 F_0 - p F_0 F_1`, which act
by `e_(02)` and `e_(20)`. -/
theorem map_quasi_typeA2_010 (h : IsVectorRepA2 k t ρ Φ) :
    Φ (rMatrix.quasi k (CartanDatum.typeA 2) t [0, 1, 0]) =
      1 + (((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • upperA2 k⟦X⟧ := by
  obtain ⟨hE0, hE1, hF0, hF1, -, -, hΦ⟩ := h
  unfold upperA2
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hc := exists_q_pow_sub_inv_eq k (-t) 1
  rw [pow_one] at hc
  rw [quasi_triple k (CartanDatum.typeA 2) t (i := 0) (j := 1) (by decide) h01 h10]
  simp only [hd, pow_one]
  have hX : ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) =
      Matrix.single 0 2 1 := by
    rw [map_sub, map_mul, map_smul, map_mul, hE0, hE1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), smul_zero, sub_zero, mul_one]
  have hY : ρ (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0 -
      ((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) •
        (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1)) =
      Matrix.single 2 0 1 := by
    rw [map_sub, map_mul, map_smul, map_mul, hF0, hF1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), smul_zero, sub_zero, mul_one]
  have h0 : ρ (E k (CartanDatum.typeA 2) t 0) * ρ (E k (CartanDatum.typeA 2) t 0) = 0 := by
    rw [hE0, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h1 : ρ (E k (CartanDatum.typeA 2) t 1) * ρ (E k (CartanDatum.typeA 2) t 1) = 0 := by
    rw [hE1, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h2 : ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) *
      ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) = 0 := by
    rw [hX, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  rw [map_mul, map_mul, map_qExp_smul_tmul_of_sq_eq_zero k t ρ Φ hΦ _ _ h0 _ hc,
    map_qExp_smul_tmul_of_sq_eq_zero k t ρ Φ hΦ _ _ h1 _ hc,
    map_qExp_smul_tmul_of_sq_eq_zero k t ρ Φ hΦ _ _ h2 _ hc, hX, hY, hE0, hE1, hF0, hF1]
  refine one_add_smul_mul_three _ _ _ _ ?_ ?_ ?_
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne _ _ _ _ (by decide),
      Matrix.zero_kronecker]
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne (1 : k⟦X⟧) 1 0 2 (by decide),
      Matrix.kronecker_zero]
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne (1 : k⟦X⟧) 2 0 2 (by decide),
      Matrix.kronecker_zero]

/-- **Independence of the reduced word, in the vector representation of `U_h(𝔰𝔩₃)`.**  Along
the other reduced word `[1, 0, 1]` of the longest element the root part has the same image
`1 + (p - p⁻¹) (e_(01) ⊗ e_(10) + e_(02) ⊗ e_(20) + e_(12) ⊗ e_(21))`: there the root vectors
of `α_0 + α_1` are `E_1 E_0 - p⁻¹ E_0 E_1` and `F_0 F_1 - p F_1 F_0`, which act by
`-p⁻¹ e_(02)` and `-p e_(20)`, and the three factors come in the opposite order. -/
theorem map_quasi_typeA2_101 (h : IsVectorRepA2 k t ρ Φ) :
    Φ (rMatrix.quasi k (CartanDatum.typeA 2) t [1, 0, 1]) =
      1 + (((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • upperA2 k⟦X⟧ := by
  obtain ⟨hE0, hE1, hF0, hF1, -, -, hΦ⟩ := h
  unfold upperA2
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hc := exists_q_pow_sub_inv_eq k (-t) 1
  rw [pow_one] at hc
  rw [quasi_triple k (CartanDatum.typeA 2) t (i := 1) (j := 0) (by decide) h10 h01]
  simp only [hd, pow_one]
  have hX : ρ (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0 -
      (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1)) =
      -((((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • Matrix.single 0 2 1) := by
    rw [map_sub, map_mul, map_smul, map_mul, hE0, hE1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), zero_sub, mul_one]
  have hY : ρ (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1 -
      ((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) •
        (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0)) =
      -(((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) • Matrix.single 2 0 1) := by
    rw [map_sub, map_mul, map_smul, map_mul, hF0, hF1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), zero_sub, mul_one]
  have hXY : (-((((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧))) ⊗ₖ
      (-(((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) •
        (Matrix.single 2 0 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧))) =
      Matrix.single 0 2 1 ⊗ₖ Matrix.single 2 0 1 := by
    rw [← neg_smul, ← neg_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      neg_mul_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have h0 : ρ (E k (CartanDatum.typeA 2) t 0) * ρ (E k (CartanDatum.typeA 2) t 0) = 0 := by
    rw [hE0, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h1 : ρ (E k (CartanDatum.typeA 2) t 1) * ρ (E k (CartanDatum.typeA 2) t 1) = 0 := by
    rw [hE1, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h2 : ρ (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0 -
      (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1)) *
      ρ (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0 -
      (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1)) = 0 := by
    rw [hX, neg_mul_neg, smul_mul_smul_comm, Matrix.single_mul_single_of_ne _ _ _ _ (by decide),
      smul_zero]
  rw [map_mul, map_mul, map_qExp_smul_tmul_of_sq_eq_zero k t ρ Φ hΦ _ _ h1 _ hc,
    map_qExp_smul_tmul_of_sq_eq_zero k t ρ Φ hΦ _ _ h0 _ hc,
    map_qExp_smul_tmul_of_sq_eq_zero k t ρ Φ hΦ _ _ h2 _ hc, hX, hY, hXY, hE0, hE1, hF0, hF1,
    one_add_smul_mul_three _ _ _ _ ?_ ?_ ?_]
  · congr 2
    abel
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne (1 : k⟦X⟧) 1 2 0 (by decide),
      Matrix.zero_kronecker]
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne (1 : k⟦X⟧) 1 2 0 (by decide),
      Matrix.zero_kronecker]
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne (1 : k⟦X⟧) 0 2 0 (by decide),
      Matrix.zero_kronecker]

/-- **The Cartan part in the vector representation of `U_h(𝔰𝔩₃)`.**  When `H_0` and `H_1` act
by `diag (1, -1, 0)` and `diag (0, 1, -1)`, the Cartan part at `s` is the diagonal matrix with
the entries `e^{2 s h / 3}` at `e_a ⊗ e_a` and `e^{- s h / 3}` at `e_a ⊗ e_b`, `a ≠ b`: the
exponents are the values `δ_ab - 1/3` of the invariant form on the weights of the vector
representation. -/
theorem map_cartan_typeA2 (h : IsVectorRepA2 k t ρ Φ) (s : k⟦X⟧) :
    Φ (rMatrix.cartan k (CartanDatum.typeA 2) t s) = diagA2 k s := by
  obtain ⟨-, -, -, -, hH0, hH1, hΦ⟩ := h
  unfold diagA2
  rw [cartan_typeA_two, Hadic.map_exp k Φ ⟨s • _, by rw [mul_smul]⟩]
  simp only [map_smul, map_add, hΦ, hH0, hH1, Matrix.diagonal_kronecker_diagonal]
  have hd : ((X * s : k⟦X⟧) •
      ((PowerSeries.C (algebraMap ℚ k (2 / 3)) : k⟦X⟧) •
          (Matrix.diagonal fun mn : Fin 3 × Fin 3 =>
            (![1, -1, 0] mn.1 : k⟦X⟧) * ![1, -1, 0] mn.2) +
        (PowerSeries.C (algebraMap ℚ k (1 / 3)) : k⟦X⟧) •
          (Matrix.diagonal fun mn : Fin 3 × Fin 3 =>
            (![1, -1, 0] mn.1 : k⟦X⟧) * ![0, 1, -1] mn.2) +
        ((PowerSeries.C (algebraMap ℚ k (1 / 3)) : k⟦X⟧) •
            (Matrix.diagonal fun mn : Fin 3 × Fin 3 =>
              (![0, 1, -1] mn.1 : k⟦X⟧) * ![1, -1, 0] mn.2) +
          (PowerSeries.C (algebraMap ℚ k (2 / 3)) : k⟦X⟧) •
            (Matrix.diagonal fun mn : Fin 3 × Fin 3 =>
              (![0, 1, -1] mn.1 : k⟦X⟧) * ![0, 1, -1] mn.2)))) =
      Matrix.diagonal fun ab : Fin 3 × Fin 3 =>
        X * (s * PowerSeries.C (algebraMap ℚ k (if ab.1 = ab.2 then 2 / 3 else -1 / 3)) :
          k⟦X⟧) := by
    have e2 : (PowerSeries.C (algebraMap ℚ k (2 / 3)) : k⟦X⟧) =
        2 * PowerSeries.C (algebraMap ℚ k (1 / 3)) := by
      have h : (2 / 3 : ℚ) = 2 * (1 / 3) := by norm_num
      rw [h, map_mul, map_mul, map_ofNat, map_ofNat]
    have e3 : (PowerSeries.C (algebraMap ℚ k (-1 / 3)) : k⟦X⟧) =
        -PowerSeries.C (algebraMap ℚ k (1 / 3)) := by
      have h : (-1 / 3 : ℚ) = -(1 / 3) := by norm_num
      rw [h, map_neg, map_neg]
    simp only [apply_ite (algebraMap ℚ k), apply_ite (PowerSeries.C (R := k)), e2, e3]
    generalize (PowerSeries.C (algebraMap ℚ k (1 / 3)) : k⟦X⟧) = c
    refine Matrix.ext fun a b => ?_
    by_cases hab : a = b
    · subst hab
      obtain ⟨a1, a2⟩ := a
      fin_cases a1 <;> fin_cases a2 <;> simp <;> ring
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.smul_apply]
  rw [hd, Hadic.exp_diagonal k fun ab => by simp]
  rfl

/-- **The R-matrix of the vector representation of `U_h(𝔰𝔩₃)`.**  Along each of the two reduced
words `[0, 1, 0]` and `[1, 0, 1]` of the longest element, the product of the root part and the
Cartan part at `s` acts on the tensor square of the vector representation by
`(1 + (p - p⁻¹) ∑_(a < b) e_(ab) ⊗ e_(ba)) diag (e^{s h (δ_ab - 1/3)})`, `p = e^{-t h}`; at
`s = -t` this is `p^{-1/3} (p ∑_a e_(aa) ⊗ e_(aa) + ∑_(a ≠ b) e_(aa) ⊗ e_(bb) +
(p - p⁻¹) ∑_(a < b) e_(ab) ⊗ e_(ba))`, the R-matrix of the vector representation of
`U_q(𝔰𝔩₃)`. -/
theorem map_quasi_mul_cartan_typeA2 {w : List (Fin 2)} (hw : w = [0, 1, 0] ∨ w = [1, 0, 1])
    (h : IsVectorRepA2 k t ρ Φ) (s : k⟦X⟧) :
    Φ (rMatrix.quasi k (CartanDatum.typeA 2) t w * rMatrix.cartan k (CartanDatum.typeA 2) t s) =
      (1 + (((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • upperA2 k⟦X⟧) *
        diagA2 k s := by
  rw [map_mul, map_cartan_typeA2 k t ρ Φ h s]
  rcases hw with rfl | rfl
  · rw [map_quasi_typeA2_010 k t ρ Φ h]
  · rw [map_quasi_typeA2_101 k t ρ Φ h]

/-- **`QuantumGroup.UhB.rMatrix` in the vector representation of `U_h(𝔰𝔩₃)`.**  Along each of the
two reduced words of the longest element the R-matrix `R̃ R̊` acts on the tensor square of the
vector representation by
`(1 + (p - p⁻¹) ∑_(a < b) e_(ab) ⊗ e_(ba)) diag (p^{δ_ab - 1/3})`, `p = e^{-t h}`, the R-matrix
of the vector representation of `U_q(𝔰𝔩₃)`. -/
theorem map_rMatrix_typeA2 (hC : (CartanDatum.typeA 2).IsFiniteType) {w : List (Fin 2)}
    (hw : w = [0, 1, 0] ∨ w = [1, 0, 1]) (h : IsVectorRepA2 k t ρ Φ) :
    Φ (rMatrix k (CartanDatum.typeA 2) t hC w) =
      (1 + (((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • upperA2 k⟦X⟧) *
        diagA2 k (-t) :=
  map_quasi_mul_cartan_typeA2 k t ρ Φ hw h (-t)

/-- The vector representation of `U_h(𝔰𝔩₃)` and its tensor square satisfy `IsVectorRepA2`. -/
theorem isVectorRepA2_vectorRepA2 :
    IsVectorRepA2 k t (vectorRepA2 k t) (Hadic.tensorRep k (vectorRepA2 k t) (vectorRepA2 k t)) :=
  ⟨vectorRepA2_E_zero k t, vectorRepA2_E_one k t, vectorRepA2_F_zero k t, vectorRepA2_F_one k t,
    vectorRepA2_H_zero k t, vectorRepA2_H_one k t, Hadic.tensorRep_tmul k _ _⟩

/-- The Cartan datum of type `A₂` is of finite type, a vector representation `ρ` of `U_h(𝔰𝔩₃)`
and a map `Φ` with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b` exist, and there the R-matrix `R̃ R̊` along either
reduced word of the longest element is the R-matrix of the vector representation of
`U_q(𝔰𝔩₃)`, `q = e^{-t h}`. -/
theorem exists_map_rMatrix_typeA2 :
    ∃ (hC : (CartanDatum.typeA 2).IsFiniteType)
      (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t)
        (UhB k (CartanDatum.typeA 2) t) →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧),
      IsVectorRepA2 k t ρ Φ ∧
      ∀ w : List (Fin 2), w = [0, 1, 0] ∨ w = [1, 0, 1] →
        Φ (rMatrix k (CartanDatum.typeA 2) t hC w) =
          (1 + (((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            upperA2 k⟦X⟧) * diagA2 k (-t) :=
  ⟨Sl3Vector.isFiniteType_typeA_two, vectorRepA2 k t,
    Hadic.tensorRep k (vectorRepA2 k t) (vectorRepA2 k t), isVectorRepA2_vectorRepA2 k t,
    fun _ hw => map_rMatrix_typeA2 k t _ _ _ hw (isVectorRepA2_vectorRepA2 k t)⟩

end TypeA2

section OpRankTwo

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- Type `A₂`: along the word `[i, j, i]` with `a_ij = a_ji = -1` the root vectors of the
quasi-R-matrix are `E_i`, `E_i E_j - v_i⁻¹ E_j E_i`, `E_j` and `F_i`, `F_j F_i - v_i F_i F_j`,
`F_j` (the braid operators at `v = e^{t h}` satisfy `T_i T_j (E_i) = E_j` and
`T_i T_j (F_i) = F_j`), and the term at the family `n` is the product of the scalars
`(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} (v_r - v_r⁻¹)^{n_r}` times
`F_j^{(n_2)} (F_j F_i - v_i F_i F_j)^{(n_1)} F_i^{(n_0)} ⊗̂
E_j^{n_2} (E_i E_j - v_i⁻¹ E_j E_i)^{n_1} E_i^{n_0}`: the factors of the last position stand on
the left. -/
theorem term_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (n : Fin 3 → ℕ) :
    quasiRMatrixOp.term k C t [i, j, i] n =
      (termCoeff k C t i (n 2) * (termCoeff k C t j (n 1) * termCoeff k C t i (n 0))) •
        Hadic.tmul k
          (dividedPowerB (q k t ^ C.d i) (F k C t j) (n 2) *
            (dividedPowerB (q k t ^ C.d j)
                (F k C t j * F k C t i -
                  ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) • (F k C t i * F k C t j)) (n 1) *
              dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0)))
          (E k C t j ^ n 2 *
            ((E k C t i * E k C t j -
                (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • (E k C t j * E k C t i)) ^ n 1 *
              E k C t i ^ n 0)) := by
  have h0 : quasiRMatrixOp.term k C t [i, j, i] n =
      Hadic.tmul k
        ((((-1) ^ n 2 * (((q k t ^ C.d i) ^ (-((n 2).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i)
              (rootVectorF (q k t) C (E k C t) (F k C t)
                (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
                (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (2 : Fin 3))
              (n 2)) *
          ((((-1) ^ n 1 * (((q k t ^ C.d j) ^ (-((n 1).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d j)
              (rootVectorF (q k t) C (E k C t) (F k C t)
                (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
                (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (1 : Fin 3))
              (n 1)) *
          ((((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i)
              (rootVectorF (q k t) C (E k C t) (F k C t)
                (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
                (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, j, i]
                ⟨0, Nat.succ_pos _⟩) (n 0)) * 1)))
        ((((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 2) •
            rootVectorE (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (2 : Fin 3) ^ n 2) *
          ((((((q k t ^ C.d j : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 1) •
            rootVectorE (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, j, i] (1 : Fin 3) ^ n 1) *
          ((((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0) •
            rootVectorE (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i, j, i]
              ⟨0, Nat.succ_pos _⟩ ^ n 0) * 1))) := rfl
  rw [h0, mul_one, mul_one, rootVectorE_cons_zero, rootVectorF_cons_zero,
    rootVectorE_triple_one_of_cartan_eq_neg_one _ _ _ _ _ hij h,
    rootVectorF_triple_one_of_cartan_eq_neg_one _ _ _ _ _ hij h,
    rootVectorE_triple_theta k C t hij h h', rootVectorF_triple_theta k C t hij h h']
  simp only [smul_mul_assoc, mul_smul_comm, Hadic.smul_tmul, Hadic.tmul_smul, smul_smul]
  congr 1
  unfold termCoeff
  ring

end OpRankTwo

section OpTypeA2

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

variable (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t) (UhB k (CartanDatum.typeA 2) t)
    →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧)

/-- **The quasi-R-matrix in the vector representation of `U_h(𝔰𝔩₃)`.**  For every
representation `ρ` on `k⟦X⟧³` with the matrix units `e_(01)`, `e_(12)` for `E_0`, `E_1` and
`e_(10)`, `e_(21)` for `F_0`, `F_1`, and every algebra map `Φ` on the completed tensor square
with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`, the quasi-R-matrix along the reduced word `[0, 1, 0]` of the
longest element is `1 - (v - v⁻¹) (e_(10) ⊗ e_(01) + e_(20) ⊗ e_(02) + e_(21) ⊗ e_(12))`,
`v = e^{t h}`: the root vectors of `α_0 + α_1` are `F_1 F_0 - v F_0 F_1` and
`E_0 E_1 - v⁻¹ E_1 E_0`, which act by `e_(20)` and `e_(02)`, and all terms with two or more
nonzero exponents vanish. -/
theorem map_quasiRMatrixOp_typeA2_010 (h : IsVectorRepA2 k t ρ Φ) :
    Φ (quasiRMatrixOp k (CartanDatum.typeA 2) t [0, 1, 0]) =
      1 - (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • lowerA2 k⟦X⟧ := by
  obtain ⟨hE0, hE1, hF0, hF1, -, -, hΦ⟩ := h
  unfold lowerA2
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hX : ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      (((q k t ^ (CartanDatum.typeA 2).d 0)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) =
      Matrix.single 0 2 1 := by
    rw [map_sub, map_mul, map_smul, map_mul, hE0, hE1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), smul_zero, sub_zero, mul_one]
  have hY : ρ (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0 -
      ((q k t ^ (CartanDatum.typeA 2).d 0 : k⟦X⟧ˣ) : k⟦X⟧) •
        (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1)) =
      Matrix.single 2 0 1 := by
    rw [map_sub, map_mul, map_smul, map_mul, hF0, hF1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), smul_zero, sub_zero, mul_one]
  have he0 : ρ (E k (CartanDatum.typeA 2) t 0) * ρ (E k (CartanDatum.typeA 2) t 0) = 0 := by
    rw [hE0, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have he2 : ρ (E k (CartanDatum.typeA 2) t 1) * ρ (E k (CartanDatum.typeA 2) t 1) = 0 := by
    rw [hE1, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have he1 : ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      (((q k t ^ (CartanDatum.typeA 2).d 0)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) *
      ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      (((q k t ^ (CartanDatum.typeA 2).d 0)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) = 0 := by
    rw [hX, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h := map_hasSum_triple k t ρ ρ Φ hΦ _ _ _ _ _ _ _ _ _ he0 he1 he2 _
    (hasSum_quasiRMatrixOp k (CartanDatum.typeA 2) t [0, 1, 0])
    (term_triple k (CartanDatum.typeA 2) t (i := 0) (j := 1) (by decide) h01 h10)
  have c0 : Nat.choose 0 2 = 0 := rfl
  have c1 : Nat.choose 1 2 = 0 := rfl
  have z1 : (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) * Matrix.single 0 1 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have z2 : (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) * Matrix.single 0 1 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have z3 : (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) * Matrix.single 0 2 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  rw [h, hX, hY, hE0, hE1, hF0, hF1, z1, z2, z3, mul_zero]
  simp only [termCoeff, hd, c0, c1, Matrix.kronecker_zero, smul_zero, add_zero, pow_one, pow_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Nat.cast_zero, neg_zero, zpow_zero, Units.val_one, mul_one, one_mul,
    one_smul]
  rw [neg_one_mul, neg_smul, neg_smul, neg_smul, smul_add, smul_add]
  abel

/-- **Independence of the reduced word for `Θ`, in the vector representation of `U_h(𝔰𝔩₃)`.**
Along the other reduced word `[1, 0, 1]` of the longest element the quasi-R-matrix has the same
image `1 - (v - v⁻¹) (e_(10) ⊗ e_(01) + e_(20) ⊗ e_(02) + e_(21) ⊗ e_(12))`: there the root
vectors of `α_0 + α_1` are `F_0 F_1 - v F_1 F_0` and `E_1 E_0 - v⁻¹ E_0 E_1`, which act by
`-v e_(20)` and `-v⁻¹ e_(02)`. -/
theorem map_quasiRMatrixOp_typeA2_101 (h : IsVectorRepA2 k t ρ Φ) :
    Φ (quasiRMatrixOp k (CartanDatum.typeA 2) t [1, 0, 1]) =
      1 - (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • lowerA2 k⟦X⟧ := by
  obtain ⟨hE0, hE1, hF0, hF1, -, -, hΦ⟩ := h
  unfold lowerA2
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hX : ρ (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0 -
      (((q k t ^ (CartanDatum.typeA 2).d 1)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1)) =
      -((((q k t ^ (CartanDatum.typeA 2).d 1)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • Matrix.single 0 2 1) := by
    rw [map_sub, map_mul, map_smul, map_mul, hE0, hE1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), zero_sub, mul_one]
  have hY : ρ (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1 -
      ((q k t ^ (CartanDatum.typeA 2).d 1 : k⟦X⟧ˣ) : k⟦X⟧) •
        (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0)) =
      -(((q k t ^ (CartanDatum.typeA 2).d 1 : k⟦X⟧ˣ) : k⟦X⟧) • Matrix.single 2 0 1) := by
    rw [map_sub, map_mul, map_smul, map_mul, hF0, hF1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), zero_sub, mul_one]
  have hYX : (-(((q k t ^ (CartanDatum.typeA 2).d 1 : k⟦X⟧ˣ) : k⟦X⟧) •
        (Matrix.single 2 0 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧))) ⊗ₖ
      (-((((q k t ^ (CartanDatum.typeA 2).d 1)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧))) =
      Matrix.single 2 0 1 ⊗ₖ Matrix.single 0 2 1 := by
    rw [← neg_smul, ← neg_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      neg_mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have he0 : ρ (E k (CartanDatum.typeA 2) t 1) * ρ (E k (CartanDatum.typeA 2) t 1) = 0 := by
    rw [hE1, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have he2 : ρ (E k (CartanDatum.typeA 2) t 0) * ρ (E k (CartanDatum.typeA 2) t 0) = 0 := by
    rw [hE0, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have he1 : ρ (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0 -
      (((q k t ^ (CartanDatum.typeA 2).d 1)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1)) *
      ρ (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0 -
      (((q k t ^ (CartanDatum.typeA 2).d 1)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1)) = 0 := by
    rw [hX, neg_mul_neg, smul_mul_smul_comm, Matrix.single_mul_single_of_ne _ _ _ _ (by decide),
      smul_zero]
  have h := map_hasSum_triple k t ρ ρ Φ hΦ _ _ _ _ _ _ _ _ _ he0 he1 he2 _
    (hasSum_quasiRMatrixOp k (CartanDatum.typeA 2) t [1, 0, 1])
    (term_triple k (CartanDatum.typeA 2) t (i := 1) (j := 0) (by decide) h10 h01)
  have c0 : Nat.choose 0 2 = 0 := rfl
  have c1 : Nat.choose 1 2 = 0 := rfl
  have z1 : (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) * Matrix.single 1 2 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have z2 : (Matrix.single 1 0 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) * Matrix.single 2 1 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have z3 : (Matrix.single 1 0 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) * Matrix.single 2 0 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  rw [h, hX, hY, hYX, hE0, hE1, hF0, hF1]
  simp only [termCoeff, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, z1, z2, z3, smul_zero,
    neg_zero, mul_zero, Matrix.kronecker_zero, Matrix.zero_kronecker, add_zero, hd, c0, c1,
    pow_one, pow_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, zpow_zero, Units.val_one, mul_one,
    one_mul, one_smul]
  rw [neg_smul, neg_smul, neg_smul, smul_add, smul_add]
  abel

/-- The matrix `lowerA2 R = ∑_(a < b) e_(ba) ⊗ e_(ab)` has square zero. -/
theorem lowerA2_mul_self (R : Type*) [CommRing R] : lowerA2 R * lowerA2 R = 0 := by
  unfold lowerA2
  have hz : ∀ a b c d : Fin 3, b ≠ c →
      (Matrix.single a b 1 : Matrix (Fin 3) (Fin 3) R) * Matrix.single c d 1 = 0 :=
    fun a b c d h => Matrix.single_mul_single_of_ne _ _ _ _ h _
  simp only [mul_add, add_mul, ← Matrix.mul_kronecker_mul,
    hz _ _ _ _ (by decide : (0 : Fin 3) ≠ 1), hz _ _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    hz _ _ _ _ (by decide : (1 : Fin 3) ≠ 2), hz _ _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    hz _ _ _ _ (by decide : (1 : Fin 3) ≠ 0), hz _ _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero]

/-- **The R-matrix `D Θ⁻¹` in the vector representation of `U_h(𝔰𝔩₃)`.**  Along each of the two
reduced words `[0, 1, 0]` and `[1, 0, 1]` of the longest element, the R-matrix `D Θ⁻¹` acts on
the tensor square of the vector representation by
`diag (e^{t h (δ_ab - 1/3)}) (1 + (v - v⁻¹) ∑_(a < b) e_(ba) ⊗ e_(ab))`, `v = e^{t h}`, that is
by `v^{-1/3} (v ∑_a e_(aa) ⊗ e_(aa) + ∑_(a ≠ b) e_(aa) ⊗ e_(bb) +
(v - v⁻¹) ∑_(a < b) e_(ba) ⊗ e_(ab))`: the R-matrix of the vector representation of
`U_q(𝔰𝔩₃)` in its lower triangular form. -/
theorem map_rMatrixOp_typeA2 (hC : (CartanDatum.typeA 2).IsFiniteType) {w : List (Fin 2)}
    (hw : w = [0, 1, 0] ∨ w = [1, 0, 1]) (h : IsVectorRepA2 k t ρ Φ) :
    Φ (rMatrixOp k (CartanDatum.typeA 2) t hC w) =
      diagA2 k t *
        (1 + (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • lowerA2 k⟦X⟧) := by
  have hN := lowerA2_mul_self k⟦X⟧
  have hΘ : Φ (quasiRMatrixOp k (CartanDatum.typeA 2) t w) =
      1 - (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • lowerA2 k⟦X⟧ := by
    rcases hw with rfl | rfl
    · exact map_quasiRMatrixOp_typeA2_010 k t ρ Φ h
    · exact map_quasiRMatrixOp_typeA2_101 k t ρ Φ h
  have hu := isUnit_quasiRMatrixOp k (CartanDatum.typeA 2) t w
  have h1 : Φ (Ring.inverse (quasiRMatrixOp k (CartanDatum.typeA 2) t w)) *
      Φ (quasiRMatrixOp k (CartanDatum.typeA 2) t w) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  have h2 : Φ (quasiRMatrixOp k (CartanDatum.typeA 2) t w) *
      (1 + (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • lowerA2 k⟦X⟧) = 1 := by
    rw [hΘ, sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hN,
      smul_zero, add_zero]
    abel
  rw [rMatrixOp, coe_diagonalPart, map_mul, left_inv_eq_right_inv h1 h2,
    map_cartan_typeA2 k t ρ Φ h t]

/-- **The two R-matrices in rank two.**  In the vector representation of `U_h(𝔰𝔩₃)` the
R-matrix `D Θ⁻¹` along either reduced word of the longest element is the inverse of the flip of
the R-matrix `R̃ R̊` along either of them: `Φ (D Θ⁻¹) Φ ((R̃ R̊)₂₁) = 1`. -/
theorem map_rMatrixOp_mul_map_comm_rMatrix_typeA2 (hC : (CartanDatum.typeA 2).IsFiniteType)
    {w w' : List (Fin 2)} (hw : w = [0, 1, 0] ∨ w = [1, 0, 1])
    (hw' : w' = [0, 1, 0] ∨ w' = [1, 0, 1]) (h : IsVectorRepA2 k t ρ Φ) :
    Φ (rMatrixOp k (CartanDatum.typeA 2) t hC w) *
      Φ (Hadic.completedTensorComm k (UhB k (CartanDatum.typeA 2) t)
        (UhB k (CartanDatum.typeA 2) t) (rMatrix k (CartanDatum.typeA 2) t hC w')) = 1 := by
  have h3 := map_rMatrixOp_typeA2 k t ρ Φ hC hw h
  obtain ⟨hE0, hE1, hF0, hF1, hH0, hH1, hΦ⟩ := h
  have hΨ : ∀ a b,
      ((Matrix.reindexAlgEquiv k⟦X⟧ k⟦X⟧ (Equiv.prodComm (Fin 3) (Fin 3))).toAlgHom.comp
        (Φ.comp (Hadic.completedTensorComm k (UhB k (CartanDatum.typeA 2) t)
          (UhB k (CartanDatum.typeA 2) t)))) (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b := fun a b => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Hadic.completedTensorComm_tmul, hΦ]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp [mul_comm]
  have h1 := map_quasi_mul_cartan_typeA2 k t ρ _ hw' ⟨hE0, hE1, hF0, hF1, hH0, hH1, hΨ⟩ (-t)
  have h2 : Φ (Hadic.completedTensorComm k (UhB k (CartanDatum.typeA 2) t)
      (UhB k (CartanDatum.typeA 2) t) (rMatrix k (CartanDatum.typeA 2) t hC w')) =
      Matrix.reindexAlgEquiv k⟦X⟧ k⟦X⟧ (Equiv.prodComm (Fin 3) (Fin 3))
        (((Matrix.reindexAlgEquiv k⟦X⟧ k⟦X⟧ (Equiv.prodComm (Fin 3) (Fin 3))).toAlgHom.comp
          (Φ.comp (Hadic.completedTensorComm k (UhB k (CartanDatum.typeA 2) t)
            (UhB k (CartanDatum.typeA 2) t))))
          (rMatrix.quasi k (CartanDatum.typeA 2) t w' *
            rMatrix.cartan k (CartanDatum.typeA 2) t (-t))) := by
    rw [rMatrix, coe_inv_diagonalPart]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp
  have hK : ∀ A B : Matrix (Fin 3) (Fin 3) k⟦X⟧,
      Matrix.reindexAlgEquiv k⟦X⟧ k⟦X⟧ (Equiv.prodComm (Fin 3) (Fin 3)) (A ⊗ₖ B) = B ⊗ₖ A :=
    fun A B => by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp [mul_comm]
  have hD : ∀ d : Fin 3 × Fin 3 → k⟦X⟧, (∀ a b, d (a, b) = d (b, a)) →
      Matrix.reindexAlgEquiv k⟦X⟧ k⟦X⟧ (Equiv.prodComm (Fin 3) (Fin 3)) (Matrix.diagonal d) =
        Matrix.diagonal d := fun d hd => by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    by_cases h : (a1, a2) = (b1, b2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [hd a2 a1]
    · have h' : (a2, a1) ≠ (b2, b1) := fun h'' => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h''
        exact h rfl
      simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h']
  have hN := lowerA2_mul_self k⟦X⟧
  unfold upperA2 diagA2 at h1
  unfold lowerA2 diagA2 at h3
  unfold lowerA2 at hN
  rw [h2, h1, h3, map_mul, map_add,
    map_one, map_smul, map_add, map_add, hK, hK, hK,
    hD _ fun a b => by
      rcases eq_or_ne a b with rfl | h
      · rfl
      · simp [h, h.symm]]
  have hc : (((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) =
      -(((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
    rw [q_neg_eq, inv_inv, neg_sub]
  have hdd : (Matrix.diagonal fun ab : Fin 3 × Fin 3 =>
        ((q k (t * PowerSeries.C (algebraMap ℚ k (if ab.1 = ab.2 then 2 / 3 else -1 / 3))) :
          k⟦X⟧ˣ) : k⟦X⟧)) *
      (Matrix.diagonal fun ab : Fin 3 × Fin 3 =>
        ((q k (-t * PowerSeries.C (algebraMap ℚ k (if ab.1 = ab.2 then 2 / 3 else -1 / 3))) :
          k⟦X⟧ˣ) : k⟦X⟧)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext ab
    rw [neg_mul, q_neg_eq, Units.mul_inv]
  have hmid : ∀ (c : k⟦X⟧) (N : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧), N * N = 0 →
      (1 + c • N) * (1 + -c • N) = 1 := fun c N h0 => by
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, h0, smul_zero, add_zero,
      neg_smul]
    abel
  rw [hc, mul_assoc, ← mul_assoc (1 + _ • _), hmid _ _ hN, one_mul, hdd]

/-- The Cartan datum of type `A₂` is of finite type, a vector representation `ρ` of `U_h(𝔰𝔩₃)`
and a map `Φ` with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b` exist, and there, along either reduced word of the
longest element, the quasi-R-matrix is `1 - (v - v⁻¹) ∑_(a < b) e_(ba) ⊗ e_(ab)` and the
R-matrix `D Θ⁻¹` is `diag (e^{t h (δ_ab - 1/3)}) (1 + (v - v⁻¹) ∑_(a < b) e_(ba) ⊗ e_(ab))`,
`v = e^{t h}`. -/
theorem exists_map_rMatrixOp_typeA2 :
    ∃ (hC : (CartanDatum.typeA 2).IsFiniteType)
      (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t)
        (UhB k (CartanDatum.typeA 2) t) →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧),
      IsVectorRepA2 k t ρ Φ ∧
      ∀ w : List (Fin 2), w = [0, 1, 0] ∨ w = [1, 0, 1] →
        Φ (quasiRMatrixOp k (CartanDatum.typeA 2) t w) =
            1 - (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • lowerA2 k⟦X⟧ ∧
          Φ (rMatrixOp k (CartanDatum.typeA 2) t hC w) =
            diagA2 k t *
              (1 + (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • lowerA2 k⟦X⟧) :=
  ⟨Sl3Vector.isFiniteType_typeA_two, vectorRepA2 k t,
    Hadic.tensorRep k (vectorRepA2 k t) (vectorRepA2 k t), isVectorRepA2_vectorRepA2 k t,
    fun w hw => ⟨by
      rcases hw with rfl | rfl
      · exact map_quasiRMatrixOp_typeA2_010 k t _ _ (isVectorRepA2_vectorRepA2 k t)
      · exact map_quasiRMatrixOp_typeA2_101 k t _ _ (isVectorRepA2_vectorRepA2 k t),
      map_rMatrixOp_typeA2 k t _ _ _ hw (isVectorRepA2_vectorRepA2 k t)⟩⟩

end OpTypeA2

section TypeA2Order

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- The pair of representations of `U_h(𝔰𝔩₃)` on `k⟦X⟧³` in the tests of the order of the
products: `ρ` is the vector representation, in which `E_0`, `E_1`, `F_0`, `F_1` act by the
matrix units `e_(01)`, `e_(12)`, `e_(10)`, `e_(21)`; `ρ'` is its twist by the diagram
automorphism, in which they act by `e_(12)`, `e_(01)`, `e_(21)`, `e_(10)`; and `Φ` is an algebra
map on the completed tensor square with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ' b`. -/
def IsTwistedPairA2
    (ρ ρ' : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t) (UhB k (CartanDatum.typeA 2) t)
      →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧) : Prop :=
  ρ (E k (CartanDatum.typeA 2) t 0) = Matrix.single 0 1 1 ∧
    ρ (E k (CartanDatum.typeA 2) t 1) = Matrix.single 1 2 1 ∧
    ρ (F k (CartanDatum.typeA 2) t 0) = Matrix.single 1 0 1 ∧
    ρ (F k (CartanDatum.typeA 2) t 1) = Matrix.single 2 1 1 ∧
    ρ' (E k (CartanDatum.typeA 2) t 0) = Matrix.single 1 2 1 ∧
    ρ' (E k (CartanDatum.typeA 2) t 1) = Matrix.single 0 1 1 ∧
    ρ' (F k (CartanDatum.typeA 2) t 0) = Matrix.single 2 1 1 ∧
    ρ' (F k (CartanDatum.typeA 2) t 1) = Matrix.single 1 0 1 ∧
    ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ' b

variable (ρ ρ' : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t) (UhB k (CartanDatum.typeA 2) t)
    →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧)

/-- **The order of the product in the quasi-R-matrix, on one term.**  In `U_h(𝔰𝔩₃)` let `ρ` be
the vector representation, `ρ'` its twist by the diagram automorphism and
`Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ' b`, so that `F_0`, `F_1` act by `e_(10)`, `e_(21)` in the first tensor
factor and `E_0`, `E_1` by `e_(12)`, `e_(01)` in the second.  Along the reduced word `[0, 1, 0]`
of the longest element the term at the triple `(1, 0, 1)` is `(v - v⁻¹)² F_1 F_0 ⊗̂ E_1 E_0`: the
root vectors of the last position come first, and `Φ` sends it to `(v - v⁻¹)² e_(20) ⊗ e_(02)`.
With the products taken from the first position to the last it would be a multiple of
`F_0 F_1 ⊗̂ E_0 E_1`, which `Φ` sends to `0`. -/
theorem map_term_typeA2_010 (h : IsTwistedPairA2 k t ρ ρ' Φ) :
    Φ (quasiRMatrixOp.term k (CartanDatum.typeA 2) t [0, 1, 0] ![1, 0, 1]) =
      ((((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2) •
        ((Matrix.single 2 0 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) ⊗ₖ Matrix.single 0 2 1) := by
  obtain ⟨-, -, hF0, hF1, hE0, hE1, -, -, hΦ⟩ := h
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  rw [term_triple k (CartanDatum.typeA 2) t (i := 0) (j := 1) (by decide) h01 h10]
  simp only [termCoeff, hd, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dividedPower_one, dividedPower_zero, pow_zero, one_mul,
    mul_one, map_smul, hΦ, map_mul, hF0, hF1, hE0, hE1, Matrix.single_mul_single_same]
  congr 1
  simp
  ring

/-- **The root vectors of the quasi-R-matrix, on one term.**  With `ρ`, `ρ'` and `Φ` as in
`IsTwistedPairA2`, the term of the quasi-R-matrix along the reduced word `[0, 1, 0]` at the
triple `(0, 1, 0)` is `-(v - v⁻¹) (F_1 F_0 - v F_0 F_1) ⊗̂ (E_0 E_1 - v⁻¹ E_1 E_0)`, in the root
vectors of `α_0 + α_1` formed with the braid operators at `v = e^{t h}`, and `Φ` sends it to
`(v - v⁻¹) v⁻¹ e_(20) ⊗ e_(02)`.  With the root vectors for the inverse parameter, in which `v`
and `v⁻¹` are exchanged, the scalar would be `(v - v⁻¹) v`. -/
theorem map_term_typeA2_010_middle (h : IsTwistedPairA2 k t ρ ρ' Φ) :
    Φ (quasiRMatrixOp.term k (CartanDatum.typeA 2) t [0, 1, 0] ![0, 1, 0]) =
      ((((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
          (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((Matrix.single 2 0 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) ⊗ₖ Matrix.single 0 2 1) := by
  obtain ⟨-, -, hF0, hF1, hE0, hE1, -, -, hΦ⟩ := h
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  rw [term_triple k (CartanDatum.typeA 2) t (i := 0) (j := 1) (by decide) h01 h10]
  simp only [termCoeff, hd, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dividedPower_one, dividedPower_zero, pow_zero, one_mul,
    mul_one, map_smul, hΦ, map_mul, map_sub, hF0, hF1, hE0, hE1, Matrix.single_mul_single_same]
  rw [Matrix.single_mul_single_of_ne _ _ _ _ (show (0 : Fin 3) ≠ 2 by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (2 : Fin 3) ≠ 0 by decide), smul_zero, sub_zero,
    zero_sub, ← neg_smul, Matrix.kronecker_smul, smul_smul]
  congr 1
  simp
  ring

/-- **The order of the product in the quasi-R-matrix, in rank two.**  With the vector
representation `ρ` of `U_h(𝔰𝔩₃)`, its twist `ρ'` and `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ' b`, the
quasi-R-matrix along the reduced word `[0, 1, 0]` of the longest element has the entry `v² - 1`
at the row `(2, 0)` and the column `(0, 2)`, `v = e^{t h}`: the term `F_1 F_0 ⊗̂ E_1 E_0`
contributes `(v - v⁻¹)²` and the term of the root vectors of `α_0 + α_1` contributes
`(v - v⁻¹) v⁻¹`.  With the products taken from the first position to the last the first
contribution is absent and the entry is `1 - v⁻²`. -/
theorem map_quasiRMatrixOp_typeA2_010_twist_apply (h : IsTwistedPairA2 k t ρ ρ' Φ) :
    Φ (quasiRMatrixOp k (CartanDatum.typeA 2) t [0, 1, 0]) (2, 0) (0, 2) =
      ((q k t : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 - 1 := by
  obtain ⟨-, -, hF0, hF1, hE0, hE1, -, -, hΦ⟩ := h
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hX : ρ' (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      (((q k t ^ (CartanDatum.typeA 2).d 0)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) =
      -((((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • Matrix.single 0 2 1) := by
    rw [map_sub, map_mul, map_smul, map_mul, hE0, hE1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), zero_sub, mul_one, hd, pow_one]
  have hY : ρ (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0 -
      ((q k t ^ (CartanDatum.typeA 2).d 0 : k⟦X⟧ˣ) : k⟦X⟧) •
        (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1)) =
      Matrix.single 2 0 1 := by
    rw [map_sub, map_mul, map_smul, map_mul, hF0, hF1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), smul_zero, sub_zero, mul_one]
  have h := map_hasSum_triple k t ρ ρ' Φ hΦ _ _ _ _ _ _ _ _ _
    (by rw [hE0, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)])
    (by rw [hX, neg_mul_neg, smul_mul_smul_comm,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), smul_zero])
    (by rw [hE1, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]) _
    (hasSum_quasiRMatrixOp k (CartanDatum.typeA 2) t [0, 1, 0])
    (term_triple k (CartanDatum.typeA 2) t (i := 0) (j := 1) (by decide) h01 h10)
  rw [h, hX, hY, hF0, hF1, hE0, hE1]
  have hxy : ((q k t : k⟦X⟧ˣ) : k⟦X⟧) * (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := Units.mul_inv _
  simp [termCoeff, hd]
  linear_combination (-1 : k⟦X⟧) * hxy

/-- **The order of the product in the root part, in rank two.**  With the vector
representation `ρ` of `U_h(𝔰𝔩₃)`, its twist `ρ'` and `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ' b`, so that `E_0`,
`E_1` act by `e_(01)`, `e_(12)` in the first tensor factor and `F_0`, `F_1` by `e_(21)`,
`e_(10)` in the second, the root part along the reduced word `[0, 1, 0]` of the longest element
has the entry `p⁻² - 1` at the row `(0, 2)` and the column `(2, 0)`, `p = e^{-t h}`: the product
of the first and the last `q`-exponential contributes `(p - p⁻¹)²` and the middle one
`-(p - p⁻¹) p`.  For the product of the three `q`-exponentials from the last position of the
word to the first the first contribution is absent and the entry is `1 - p²`. -/
theorem map_quasi_typeA2_010_twist_apply (h : IsTwistedPairA2 k t ρ ρ' Φ) :
    Φ (rMatrix.quasi k (CartanDatum.typeA 2) t [0, 1, 0]) (0, 2) (2, 0) =
      (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 - 1 := by
  obtain ⟨hE0, hE1, -, -, -, -, hF0, hF1, hΦ⟩ := h
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hc := exists_q_pow_sub_inv_eq k (-t) 1
  rw [pow_one] at hc
  have hxy : ((q k (-t) : k⟦X⟧ˣ) : k⟦X⟧) * (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 :=
    Units.mul_inv _
  rw [quasi_triple k (CartanDatum.typeA 2) t (i := 0) (j := 1) (by decide) h01 h10]
  simp only [hd, pow_one]
  rw [map_qExp_triple_twist_apply k t ρ ρ' Φ hE0 hE1 hF0 hF1 hΦ _ _ _ _ _ hc]
  linear_combination (-1 : k⟦X⟧) * hxy

/-- A pair of representations as in `IsTwistedPairA2` exists: the vector representation of
`U_h(𝔰𝔩₃)`, its twist by the diagram automorphism, and the map induced by the two on the
completed tensor square. -/
theorem exists_isTwistedPairA2 :
    ∃ (ρ ρ' : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t)
        (UhB k (CartanDatum.typeA 2) t) →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧),
      IsTwistedPairA2 k t ρ ρ' Φ :=
  ⟨vectorRepA2 k t, vectorRepA2Twist k t,
    Hadic.tensorRep k (vectorRepA2 k t) (vectorRepA2Twist k t),
    vectorRepA2_E_zero k t, vectorRepA2_E_one k t, vectorRepA2_F_zero k t, vectorRepA2_F_one k t,
    vectorRepA2Twist_E_zero k t, vectorRepA2Twist_E_one k t, vectorRepA2Twist_F_zero k t,
    vectorRepA2Twist_F_one k t, Hadic.tensorRep_tmul k _ _⟩

/-- At every parameter there are representations `ρ`, `ρ'` of `U_h(𝔰𝔩₃)` and a map `Φ` as in
`IsTwistedPairA2`, and in them the quasi-R-matrix along the reduced word `[0, 1, 0]` of the
longest element has the entry `v² - 1`, `v = e^{t h}`, at the row `(2, 0)` and the column
`(0, 2)`, and the root part along that word has the entry `p⁻² - 1`, `p = e^{-t h}`, at the row
`(0, 2)` and the column `(2, 0)`. -/
theorem exists_map_quasi_typeA2_twist :
    ∃ (ρ ρ' : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t)
        (UhB k (CartanDatum.typeA 2) t) →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧),
      IsTwistedPairA2 k t ρ ρ' Φ ∧
        Φ (quasiRMatrixOp k (CartanDatum.typeA 2) t [0, 1, 0]) (2, 0) (0, 2) =
          ((q k t : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 - 1 ∧
        Φ (rMatrix.quasi k (CartanDatum.typeA 2) t [0, 1, 0]) (0, 2) (2, 0) =
          (((q k (-t))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 - 1 := by
  obtain ⟨ρ, ρ', Φ, h⟩ := exists_isTwistedPairA2 k t
  exact ⟨ρ, ρ', Φ, h, map_quasiRMatrixOp_typeA2_010_twist_apply k t ρ ρ' Φ h,
    map_quasi_typeA2_010_twist_apply k t ρ ρ' Φ h⟩

end TypeA2Order

section TypeA2OrderNumeric

/-- At `t = 1` over `ℚ`, where `v = e^h`: for a pair of representations of `U_h(𝔰𝔩₃)` as in
`IsTwistedPairA2`, the term of the quasi-R-matrix along `[0, 1, 0]` at the triple `(1, 0, 1)`
has the coefficient `4` of `h²` in its entry at the row `(2, 0)` and the column `(0, 2)`.  With
one of its two products taken from the first position of the word to the last the entry is
`0`. -/
theorem coeff_two_map_term_typeA2_010
    (ρ ρ' : UhB ℚ (CartanDatum.typeA 2) 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 3) (Fin 3) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ (CartanDatum.typeA 2) 1) (UhB ℚ (CartanDatum.typeA 2) 1)
      →ₐ[ℚ⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ⟦X⟧)
    (h : IsTwistedPairA2 ℚ 1 ρ ρ' Φ) :
    coeff 2 (Φ (quasiRMatrixOp.term ℚ (CartanDatum.typeA 2) 1 [0, 1, 0] ![1, 0, 1])
      (2, 0) (0, 2)) = 4 := by
  have hxy : ((q ℚ 1 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (((q ℚ 1)⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := Units.mul_inv _
  have key : (((q ℚ 1 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - (((q ℚ 1)⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) ^ 2 =
      (((q ℚ 1) ^ (2 : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - 2 + (((q ℚ 1) ^ (-2 : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    linear_combination (-2 : ℚ⟦X⟧) * hxy
  have h2 : coeff 2 (2 : ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℚ)) 2, coeff_C, if_neg (by decide)]
  rw [map_term_typeA2_010 ℚ 1 ρ ρ' Φ h, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply_same, Matrix.single_apply_same, mul_one,
    smul_eq_mul, mul_one, key, map_add, map_sub, coeff_q_one_zpow, coeff_q_one_zpow, h2]
  norm_num [Nat.factorial]

/-- At `t = 1` over `ℚ`, where `v = e^h`: for a pair of representations of `U_h(𝔰𝔩₃)` as in
`IsTwistedPairA2`, the term of the quasi-R-matrix along `[0, 1, 0]` at the triple `(0, 1, 0)`
has the entry `1 - e^{-2 h}` at the row `(2, 0)` and the column `(0, 2)`, with the coefficient
`-2` of `h²`.  With the root vectors for the inverse parameter the entry is `e^{2 h} - 1`, with
the coefficient `2`. -/
theorem coeff_two_map_term_typeA2_010_middle
    (ρ ρ' : UhB ℚ (CartanDatum.typeA 2) 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 3) (Fin 3) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ (CartanDatum.typeA 2) 1) (UhB ℚ (CartanDatum.typeA 2) 1)
      →ₐ[ℚ⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ⟦X⟧)
    (h : IsTwistedPairA2 ℚ 1 ρ ρ' Φ) :
    coeff 2 (Φ (quasiRMatrixOp.term ℚ (CartanDatum.typeA 2) 1 [0, 1, 0] ![0, 1, 0])
      (2, 0) (0, 2)) = -2 := by
  have hxy : ((q ℚ 1 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (((q ℚ 1)⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := Units.mul_inv _
  have key : (((q ℚ 1 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - (((q ℚ 1)⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) *
      (((q ℚ 1)⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 - (((q ℚ 1) ^ (-2 : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
    linear_combination hxy
  rw [map_term_typeA2_010_middle ℚ 1 ρ ρ' Φ h, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply_same, Matrix.single_apply_same, mul_one,
    smul_eq_mul, mul_one, key, map_sub, coeff_q_one_zpow, coeff_one]
  norm_num [Nat.factorial]

/-- At `t = 1` over `ℚ`: for a pair of representations of `U_h(𝔰𝔩₃)` as in `IsTwistedPairA2`,
the quasi-R-matrix along the reduced word `[0, 1, 0]` has the coefficient `2` of `h²` in its
entry `e^{2 h} - 1` at the row `(2, 0)` and the column `(0, 2)`.  With the products taken from
the first position of the word to the last the entry is `1 - e^{-2 h}`, with the coefficient
`-2`. -/
theorem coeff_two_map_quasiRMatrixOp_typeA2_010_twist
    (ρ ρ' : UhB ℚ (CartanDatum.typeA 2) 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 3) (Fin 3) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ (CartanDatum.typeA 2) 1) (UhB ℚ (CartanDatum.typeA 2) 1)
      →ₐ[ℚ⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ⟦X⟧)
    (h : IsTwistedPairA2 ℚ 1 ρ ρ' Φ) :
    coeff 2 (Φ (quasiRMatrixOp ℚ (CartanDatum.typeA 2) 1 [0, 1, 0]) (2, 0) (0, 2)) = 2 := by
  rw [map_quasiRMatrixOp_typeA2_010_twist_apply ℚ 1 ρ ρ' Φ h, map_sub,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, coeff_q_one_zpow, coeff_one]
  norm_num [Nat.factorial]

/-- In Lyubashenko's normalisation `t = -1` over `ℚ`, where `p = e^h`: for a pair of
representations of `U_h(𝔰𝔩₃)` as in `IsTwistedPairA2`, the root part along the reduced word
`[0, 1, 0]` has the coefficient `2` of `h²` in its entry `e^{-2 h} - 1` at the row `(0, 2)` and
the column `(2, 0)`.  For the product of the `q`-exponentials from the last position of the
word to the first the entry is `1 - e^{2 h}`, with the coefficient `-2`. -/
theorem coeff_two_map_quasi_typeA2_010_twist
    (ρ ρ' : UhB ℚ (CartanDatum.typeA 2) (-1) →ₐ[ℚ⟦X⟧] Matrix (Fin 3) (Fin 3) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ (CartanDatum.typeA 2) (-1))
      (UhB ℚ (CartanDatum.typeA 2) (-1)) →ₐ[ℚ⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ⟦X⟧)
    (h : IsTwistedPairA2 ℚ (-1) ρ ρ' Φ) :
    coeff 2 (Φ (rMatrix.quasi ℚ (CartanDatum.typeA 2) (-1) [0, 1, 0]) (0, 2) (2, 0)) = 2 := by
  rw [map_quasi_typeA2_010_twist_apply ℚ (-1) ρ ρ' Φ h, neg_neg, map_sub,
    ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg, coeff_q_one_zpow, coeff_one]
  norm_num [Nat.factorial]

end TypeA2OrderNumeric

section DiagonalPart

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- At the parameter `t = -1` of Lyubashenko's paper the inverse of the diagonal part is the
Cartan factor `R̊ = exp (h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)` of the theorem of Drinfeld and
Jimbo. -/
theorem coe_inv_diagonalPart_neg_one (hC : C.IsFiniteType) :
    (((diagonalPart k C (-1) hC)⁻¹ : (Hadic.completedTensor k (UhB k C (-1)) (UhB k C (-1)))ˣ) :
      Hadic.completedTensor k (UhB k C (-1)) (UhB k C (-1))) =
      Hadic.exp k ((X : k⟦X⟧) • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          Hadic.tmul k (H k C (-1) i) (H k C (-1) j)) := by
  rw [coe_inv_diagonalPart]
  unfold rMatrix.cartan
  rw [neg_neg, mul_one]

/-- **Formula (69) of Habiro and Lê**: `D = exp (t h • ∑_α H_α ⊗̂ H̆_α / d_α)`, the sum over the
simple roots `α = α_i`, where `H_α = d_i • H_i` and `H̆_α / d_α = ∑_j c_ij d_j • H_j`; for
`t = 1/2` the scalar `t h` is their `h / 2`. -/
theorem coe_diagonalPart_eq_exp_sum (hC : C.IsFiniteType) :
    ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
      Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Hadic.exp k ((X * t : k⟦X⟧) • ∑ i, Hadic.tmul k (C.d i • H k C t i)
        (∑ j, (PowerSeries.C (algebraMap ℚ k (rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          H k C t j)) := by
  rw [coe_diagonalPart]
  unfold rMatrix.cartan
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hadic.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hadic.tmul_smul, ← Nat.cast_smul_eq_nsmul k⟦X⟧, Hadic.smul_tmul, smul_smul]
  congr 1
  rw [mul_assoc, map_mul, map_mul, map_natCast, map_natCast, mul_comm]

/-- **Habiro and Lê's `D`**, the case `t = 1/2` of their paper:
`D = exp ((h/2) • ∑_α H_α ⊗̂ H̆_α / d_α)`, the sum over the simple roots `α = α_i`, with
`H_α = d_i • H_i` and `H̆_α / d_α = ∑_j c_ij d_j • H_j`. -/
theorem coe_diagonalPart_of_two_mul_eq_one (hC : C.IsFiniteType) (ht : 2 * t = 1) :
    ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
      Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Hadic.exp k (((2⁻¹ : ℚ) • (X : k⟦X⟧)) • ∑ i, Hadic.tmul k (C.d i • H k C t i)
        (∑ j, (PowerSeries.C (algebraMap ℚ k (rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          H k C t j)) := by
  rw [coe_diagonalPart_eq_exp_sum]
  have h : (X * t : k⟦X⟧) = (2⁻¹ : ℚ) • (X : k⟦X⟧) := by
    have h2 : (2⁻¹ : ℚ) • (2 * t : k⟦X⟧) = t := by
      rw [two_mul, smul_add, ← add_smul]; norm_num
    rw [← h2, ht, mul_smul_comm, mul_one]
  rw [h]

/-- **Habiro and Lê's `R = D Θ⁻¹`**, the case `t = 1/2` of their paper: along every word,
`rMatrixOp` is the product of their `D = exp ((h/2) • ∑_α H_α ⊗̂ H̆_α / d_α)` and of the inverse
of the quasi-R-matrix `Θ`, which is a unit; their `R` is the case of a reduced word of the
longest element. -/
theorem rMatrixOp_of_two_mul_eq_one (hC : C.IsFiniteType) (ht : 2 * t = 1) (w : List I) :
    rMatrixOp k C t hC w =
      Hadic.exp k (((2⁻¹ : ℚ) • (X : k⟦X⟧)) • ∑ i, Hadic.tmul k (C.d i • H k C t i)
        (∑ j, (PowerSeries.C (algebraMap ℚ k (rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          H k C t j)) *
        (((isUnit_quasiRMatrixOp k C t w).unit⁻¹ :
            (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
          Hadic.completedTensor k (UhB k C t) (UhB k C t)) := by
  rw [rMatrixOp, coe_diagonalPart_of_two_mul_eq_one k C t hC ht,
    Ring.inverse_of_isUnit (isUnit_quasiRMatrixOp k C t w)]

/-- The basis `H̆_α / d_α` is dual to the basis `H_α` for the inner product
`(H_{α_i}, H_{α_l}) = d_i a_il`: `∑_j c_ij (d_j a_jl) = δ_il`. -/
theorem sum_invPairing_mul_pairing (hC : C.IsFiniteType) (i l : I) :
    ∑ j, rMatrix.invPairing C i j * (C.pairing j l : ℚ) = if i = l then 1 else 0 := by
  have h := Matrix.nonsing_inv_mul _ hC.isUnit_det_pairing
  have h' := congrFun (congrFun h i) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h'
  exact h'

/-- **Formula (70) of Habiro and Lê for the generators `E_l`**, in finite type of every rank:
`D (E_l ⊗̂ 1) D⁻¹ = E_l ⊗̂ K_l` and `D (1 ⊗̂ E_l) D⁻¹ = K_l ⊗̂ E_l`. -/
theorem diagonalPart_mul_tmul_E_mul_inv (hC : C.IsFiniteType) (l : I) :
    (diagonalPart k C t hC).val * Hadic.tmul k (E k C t l) 1 * (diagonalPart k C t hC)⁻¹.val =
        Hadic.tmul k (E k C t l) (K k C t l : UhB k C t) ∧
      (diagonalPart k C t hC).val * Hadic.tmul k 1 (E k C t l) * (diagonalPart k C t hC)⁻¹.val =
        Hadic.tmul k (K k C t l : UhB k C t) (E k C t l) := by
  have h₁ : (diagonalPart k C t hC).val * Hadic.tmul k (E k C t l) 1 =
      Hadic.tmul k (E k C t l) (K k C t l : UhB k C t) * (diagonalPart k C t hC).val :=
    cartan_self_mul_tmul_E_one k t hC l
  have h₂ : (diagonalPart k C t hC).val * Hadic.tmul k 1 (E k C t l) =
      Hadic.tmul k (K k C t l : UhB k C t) (E k C t l) * (diagonalPart k C t hC).val :=
    cartan_self_mul_tmul_one_E k t hC l
  exact ⟨by rw [h₁, mul_assoc, Units.mul_inv, mul_one],
    by rw [h₂, mul_assoc, Units.mul_inv, mul_one]⟩

/-- **Formula (70) of Habiro and Lê for the generators `F_l`**, in finite type of every rank:
`D (F_l ⊗̂ 1) D⁻¹ = F_l ⊗̂ K_l⁻¹` and `D (1 ⊗̂ F_l) D⁻¹ = K_l⁻¹ ⊗̂ F_l`. -/
theorem diagonalPart_mul_tmul_F_mul_inv (hC : C.IsFiniteType) (l : I) :
    (diagonalPart k C t hC).val * Hadic.tmul k (F k C t l) 1 * (diagonalPart k C t hC)⁻¹.val =
        Hadic.tmul k (F k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∧
      (diagonalPart k C t hC).val * Hadic.tmul k 1 (F k C t l) * (diagonalPart k C t hC)⁻¹.val =
        Hadic.tmul k (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t l) := by
  have hK : Hadic.exp k ((X * t : k⟦X⟧) • (((-1 : ℤ) * C.d l : ℤ) • H k C t l)) =
      (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
    rw [K_inv_eq_exp, ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul]
    congr 2
    push_cast
    rw [nsmul_eq_mul]
    ring
  have hF : ∀ i, H k C t i * F k C t l - F k C t l * H k C t i =
      ((-1 : ℤ) * C.cartan i l) • F k C t l := fun i => by
    rw [neg_one_mul, neg_smul, H_mul_F_sub]
  have h₁ : (diagonalPart k C t hC).val * Hadic.tmul k (F k C t l) 1 =
      Hadic.tmul k (F k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
        (diagonalPart k C t hC).val := by
    rw [← hK]
    exact cartan_mul_tmul_one_of_weight k t hC.isUnit_det_pairing t hF
  have h₂ : (diagonalPart k C t hC).val * Hadic.tmul k 1 (F k C t l) =
      Hadic.tmul k (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t l) *
        (diagonalPart k C t hC).val := by
    rw [← hK]
    exact cartan_mul_one_tmul_of_weight k t hC.isUnit_det_pairing t hF
  exact ⟨by rw [h₁, mul_assoc, Units.mul_inv, mul_one],
    by rw [h₂, mul_assoc, Units.mul_inv, mul_one]⟩

/-- The diagonal part commutes with `H_l ⊗̂ 1` and with `1 ⊗̂ H_l`: formula (70) in weight zero. -/
theorem diagonalPart_commute_tmul_H (hC : C.IsFiniteType) (l : I) :
    Commute (diagonalPart k C t hC).val (Hadic.tmul k (H k C t l) 1) ∧
      Commute (diagonalPart k C t hC).val (Hadic.tmul k 1 (H k C t l)) :=
  ⟨cartan_commute_tmul_H_one k C t t l, cartan_commute_tmul_one_H k C t t l⟩

/-- `D = D₂₁`: the diagonal part is fixed by the flip of the two tensor factors. -/
theorem completedTensorComm_diagonalPart (hC : C.IsFiniteType) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (diagonalPart k C t hC).val =
      (diagonalPart k C t hC).val :=
  completedTensorComm_cartan k C t t

/-- The diagonal part satisfies `(Δ ⊗̂ id) D = D₁₃ D₂₃` and `(id ⊗̂ Δ) D = D₁₃ D₁₂`. -/
theorem isBicharacter_diagonalPart (hC : C.IsFiniteType) :
    Hadic.IsBicharacter k (comul k C t) (diagonalPart k C t hC).val :=
  isBicharacter_cartan k C t t

/-- **Proposition 4.1.2 of Lyubashenko's paper** for the inverse of the diagonal part, in finite
type of every rank: `D⁻¹ (E_l ⊗̂ 1) D = E_l ⊗̂ K_l⁻¹` and `D⁻¹ (F_l ⊗̂ 1) D = F_l ⊗̂ K_l`; at
`t = -1` the elements `K_l⁻¹` are the `K_l` of the paper and `D⁻¹` is its Cartan part `R̊`. -/
theorem inv_diagonalPart_mul_tmul_mul (hC : C.IsFiniteType) (l : I) :
    (diagonalPart k C t hC)⁻¹.val * Hadic.tmul k (E k C t l) 1 * (diagonalPart k C t hC).val =
        Hadic.tmul k (E k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∧
      (diagonalPart k C t hC)⁻¹.val * Hadic.tmul k (F k C t l) 1 * (diagonalPart k C t hC).val =
        Hadic.tmul k (F k C t l) (K k C t l : UhB k C t) := by
  have h₁ : (diagonalPart k C t hC)⁻¹.val * Hadic.tmul k (E k C t l) 1 =
      Hadic.tmul k (E k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
        (diagonalPart k C t hC)⁻¹.val :=
    cartan_mul_tmul_E_one k t hC.isUnit_det_pairing l
  have h₂ : (diagonalPart k C t hC)⁻¹.val * Hadic.tmul k (F k C t l) 1 =
      Hadic.tmul k (F k C t l) (K k C t l : UhB k C t) * (diagonalPart k C t hC)⁻¹.val :=
    cartan_mul_tmul_F_one k t hC.isUnit_det_pairing l
  exact ⟨by rw [h₁, mul_assoc, Units.inv_mul, mul_one],
    by rw [h₂, mul_assoc, Units.inv_mul, mul_one]⟩

/-- In rank one, with symmetrizer `d`, the diagonal part is `exp (t h (d / 2) • H ⊗̂ H)`. -/
theorem coe_diagonalPart_rankOne [Subsingleton I] (hC : C.IsFiniteType) (i : I) :
    ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
      Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Hadic.exp k ((X * t : k⟦X⟧) • ((PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) •
        Hadic.tmul k (H k C t i) (H k C t i))) :=
  cartan_rankOne k C t i t

end DiagonalPart

section DiagonalPartNumeric

/-- At `t = 1`, over `ℚ`, in rank one with symmetrizer `d`: the entries of the diagonal part
`D = exp (h (d / 2) H ⊗̂ H)` in the vector representation at (highest) ⊗ (highest) and at
(highest) ⊗ (lowest) are `e^{h d / 2} = 1 + (d / 2) h + ⋯` and `e^{-h d / 2} = 1 - (d / 2) h + ⋯`;
the inverse of `D` has the two exchanged. -/
theorem coeff_one_map_diagonalPart_diag (C : CartanDatum Unit) (hC : C.IsFiniteType)
    (ρ : UhB ℚ C 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (Φ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)
    (hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (diagonalPart ℚ C 1 hC).val (0, 0) (0, 0)) = C.d () / 2 ∧
      coeff 1 (Φ (diagonalPart ℚ C 1 hC).val (0, 1) (0, 1)) = -(C.d () / 2) := by
  rw [coe_diagonalPart_rankOne ℚ C 1 hC (), map_exp_smul_tmul_H_H ρ Φ hΦ () hH,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  constructor
  · rw [q_coeff_one]
    simp
  · rw [q_coeff_one]
    simp

end DiagonalPartNumeric

end RMatrixSanity

end UhB

end QuantumGroup
