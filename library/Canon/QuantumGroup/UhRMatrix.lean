/-
The universal R-matrix of the h-adic quantum group, in its two product forms.
-/
import Canon.QuantumGroup.Uh
import Canon.QuantumGroup.RootVector
import Canon.RootSystem.Basic
import Canon.Hadic.Completion
import Canon.Hadic.Exp
import Canon.Lemmas.Hadic.Exp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The universal R-matrix of `U_h(𝔤)`

Let `C` be a Cartan datum of finite type on a finite index set `I`, with Cartan matrix `a` and
symmetrizers `d`, and let `UhB k C t` be the `h`-adic quantum group at `q = e^{t h}`.  For a word
`w` in `I`, this file defines two elements of the completed tensor square of `UhB k C t`, the
product forms of Kirillov–Reshetikhin and Levendorskii–Soibelman in which the sources write the
universal R-matrix of Drinfeld and Jimbo along a reduced word of the longest element of the Weyl
group: the element `R̃ R̊` of Lyubashenko's paper and the element `D Θ⁻¹` of Habiro and Lê.
Along such a word both are universal R-matrices for the coproduct of `UhB k C t`, over a field of
characteristic zero and when the constant coefficient of `t` is not zero.

## The Cartan part

Both forms have a factor in the completed tensor square of the Cartan subalgebra.  The diagonal
part, or Cartan part, of Habiro and Lê is the unit

`D = exp (t h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)`,

where `(c_ij)` is the inverse of the matrix `(d_i a_ij)`, which is positive definite in finite
type.  It conjugates `E_i ⊗̂ 1` to `E_i ⊗̂ K_i` and `F_i ⊗̂ 1` to `F_i ⊗̂ K_i⁻¹`, and its inverse
conjugates them to `E_i ⊗̂ K_i⁻¹` and `F_i ⊗̂ K_i`.  The form `D Θ⁻¹` has the factor `D`, and the
Cartan part `R̊` of the form `R̃ R̊` is the inverse of `D`.  The element `rMatrix.cartan k C t s`
is the same exponential with a power series `s` in the place of `t`, the family in which the
proofs compute: `D` is its value at `s = t` and `D⁻¹` its value at `s = -t`.

## The form `R̃ R̊`

Put `p = e^{-t h}`, the inverse of `q`.  The root part is

`R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)`,

the product over the positions `r` of `w` from left to right, where `p_r = p ^ d_i` for the
letter `i` at `r`, `exp_{p_r⁻²}` is the `q`-exponential and `E_r`, `F_r` are the root vectors
`UhB.posRootVectorInv`, `UhB.negRootVectorInv` of `w`, formed with the braid operators at `p` and
with the `K_i⁻¹` in the place of the `K_i`.
For `t = -1`, `p = e^h` and `K_i⁻¹ = e^{d_i h H_i}` are the `q` and `K_i` of Lyubashenko's
paper, and `R̊ = exp (h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)`.

## The form `D Θ⁻¹`

Write `v = q`, and `v_r = v ^ d_i` for the letter `i` at position `r` of `w`.  With the root
vectors `E_r`, `F_r` of `w`, the elements `UhB.posRootVector` and `UhB.negRootVector` formed with
the braid operators at `v` and the `K_i`, the quasi-R-matrix of Habiro and Lê is the sum over all
families `n` of natural numbers indexed by the positions of `w`

`Θ = ∑_n F_n ⊗̂ E_n`,

where `F_n` is the product of the `(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} F_r^{(n_r)}` and `E_n` is the
product of the `(v_r - v_r⁻¹)^{n_r} E_r^{n_r}`, both taken from the last position of `w` to the
first.  The universal R-matrix of Habiro and Lê is `D Θ⁻¹` with the Cartan part
`D = exp (t h • ∑ d_i c_ij d_j • H_i ⊗̂ H_j)`, for a reduced word of the longest element, at
`t = 1/2`, `v = e^{h/2}`.

The element `D Θ⁻¹` is not `R̃ R̊`, whose factors are of the form `E ⊗̂ F` and whose Cartan
factor stands on the right: with a universal R-matrix `R` a coproduct has a second one,
`(R₂₁)⁻¹`, and along a one-letter word `D Θ⁻¹` is `(R₂₁)⁻¹` for `R = R̃ R̊`.  For every word,
`Θ⁻¹` is the flip of the root part `R̃` of the algebra at `-t`, carried to `UhB k C t` by the
isomorphism that fixes the generators `E_i`, `F_i`, `H_i`.

## Main definitions

* `QuantumGroup.UhB.diagonalPart k C t hC`: the Cartan part `D`, a unit of the completed tensor
  square.
* `QuantumGroup.UhB.rMatrix.quasi k C t w`: the root part `R̃`.
* `QuantumGroup.UhB.rMatrix k C t hC w`: the product `R̃ R̊`, with `R̊` the inverse of `D`.
* `QuantumGroup.UhB.quasiRMatrixOp k C t w`: the quasi-R-matrix `Θ`, the sum of the terms
  `QuantumGroup.UhB.quasiRMatrixOp.term k C t w n`.
* `QuantumGroup.UhB.rMatrixOp k C t hC w`: the product `D Θ⁻¹`.
-/

namespace QuantumGroup

open PowerSeries

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The inverse `(c_ij)` of the symmetrized Cartan matrix `(d_i a_ij)` of a Cartan datum of finite
type, over the rationals: Mathlib's inverse of a matrix, which is the inverse as soon as the
determinant is not zero. -/
noncomputable def rMatrix.invPairing : Matrix I I ℚ :=
  (Matrix.of fun i j => (C.pairing i j : ℚ))⁻¹

/-- The element `exp (s h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)` of the completed tensor square of
`UhB k C t`, for a power series `s`, where `(c_ij)` is the inverse of the matrix `(d_i a_ij)`: the
family in which the proofs compute with the Cartan part.  The value of `diagonalPart` is the
case `s = t`, and its inverse, the Cartan factor `R̊` of `rMatrix`, is the case `s = -t`. -/
noncomputable def rMatrix.cartan (s : k⟦X⟧) : Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.exp k ((X * s : k⟦X⟧) • ∑ i, ∑ j,
    (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
      Hadic.tmul k (H k C t i) (H k C t j))

omit [Fintype I] [DecidableEq I] in
/-- In the completed tensor square of `UhB k C t`, the exponentials `exp (s h • y)` and
`exp (s' h • y)` are inverse to each other when `s + s' = 0`. -/
theorem exp_mul_exp_of_add_eq_zero (y : Hadic.completedTensor k (UhB k C t) (UhB k C t))
    {s s' : k⟦X⟧} (h : s + s' = 0) :
    Hadic.exp k ((X * s : k⟦X⟧) • y) * Hadic.exp k ((X * s' : k⟦X⟧) • y) = 1 := by
  rw [mul_smul, mul_smul, ← Hadic.exp_smul_add k ((Commute.refl y).smul_left s |>.smul_right s'),
    ← add_smul, h, zero_smul, smul_zero, Hadic.exp_zero]

/-- The diagonal part, or Cartan part, `D = exp (t h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)` of the
universal R-matrix of the `h`-adic quantum group `UhB k C t` of a Cartan datum `C` of finite type:
a unit of the completed tensor square, with inverse
`exp (-t h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)`.  Here `(c_ij)` is the inverse of the matrix
`(d_i a_ij)` of the pairing of the simple roots.

See more: habiro-le-unified-simple-lie p.43
Convention: Habiro and Lê's `D` is the case `t = 1/2`: `X * t` is their `h/2`, `H_α` is `d_i • H_i` and `H̆_α / d_α` is `∑_j c_ij d_j • H_j`; `(c_ij)`, the inverse of `(d_i a_ij)`, exists since `C` is of finite type; Lyubashenko prints this formula, `exp ((h/2) ∑ c_ij H_i ⊗ H_j)`, with `H_i` for `H_α`. -/
noncomputable def diagonalPart (_hC : C.IsFiniteType) :
    (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ where
  val := Hadic.exp k ((X * t : k⟦X⟧) • ∑ i, ∑ j,
    (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
      Hadic.tmul k (H k C t i) (H k C t j))
  inv := Hadic.exp k ((X * -t : k⟦X⟧) • ∑ i, ∑ j,
    (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
      Hadic.tmul k (H k C t i) (H k C t j))
  val_inv := exp_mul_exp_of_add_eq_zero k C t _ (add_neg_cancel t)
  inv_val := exp_mul_exp_of_add_eq_zero k C t _ (neg_add_cancel t)

/-- The root part `R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)` of the universal R-matrix
of the `h`-adic quantum group `UhB k C t` along a word `w` in the index set, an element of the
completed tensor square: the product, from the first position of `w` to the last, of the
`q`-exponentials at the base `p_r⁻²`, where `p = e^{-t h}`, `p_r = p ^ d_i` for the letter `i`
at position `r`, and `E_r`, `F_r` are the root vectors `posRootVectorInv k C t w r` and
`negRootVectorInv k C t w r` of `w` at that position, formed with the braid operators at the
parameter `p` and with `K_i⁻¹` in the place of `K_i`.

When `w` is a reduced word of the longest element of the Weyl group, its positions list the
positive roots `β`, and `p_r` is `e^{-t h (β|β)/2}` for the root of the position `r`.

See more: lyubashenko-invariants-mcg p.22
Convention: `w` is any word; Lyubashenko's `R̃` is the case of a reduced word of the longest element, whose positions list the positive roots `β` in his order, at `t = -1`, where `e^{-t h}`, `K_i⁻¹` and `p_r` are his `q`, `K_i` and `q_β`. -/
noncomputable def rMatrix.quasi (w : List I) : Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  (List.ofFn fun r : Fin w.length =>
    Hadic.qExp k (((q k (-t) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
      ((((q k (-t) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k (-t) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        Hadic.tmul k (posRootVectorInv k C t w r) (negRootVectorInv k C t w r))).prod

/-- The universal R-matrix `R = R̃ R̊` of the `h`-adic quantum group `UhB k C t` of a Cartan datum
`C` of finite type, along a word `w` in the index set, an element of the completed tensor
square: the product of the root part `R̃ = rMatrix.quasi k C t w` and of the Cartan part `R̊`, the
inverse of the diagonal part `D = diagonalPart k C t hC`.  With `p = e^{-t h}`, the inverse of
`q = e^{t h}`, and `p_r = p ^ d_i` for the letter `i` at position `r` of `w`,

* `R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)`, the product of `q`-exponentials over the
  positions of `w` from first to last, `E_r` and `F_r` being the root vectors of `w` formed with
  the braid operators at `p` and with `K_i⁻¹ = e^{-d_i t h H_i}` in the place of `K_i`;
* `R̊ = D⁻¹ = exp (-t h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)`, with `(c_ij)` the inverse of
  `(d_i a_ij)`.

When `w` is a reduced word of the longest element of the Weyl group, its positions list the
positive roots `β`, `p_r` is `e^{-t h (β|β)/2}` for the root of the position `r`, and `R` is the
element of the theorem of Drinfeld and Jimbo, for the coproduct with
`Δ E_i = E_i ⊗̂ 1 + K_i ⊗̂ E_i`, `Δ F_i = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`.

See more: lyubashenko-invariants-mcg p.22
Convention: `w` is any word; Lyubashenko's `R` is the case of a reduced word of the longest element, at `t = -1`, where `e^{-t h}`, `K_i⁻¹` are his `q`, `K_i`; the Cartan factor is `exp (h ∑ d_i c_ij d_j H_i ⊗ H_j)`, for which his Proposition 4.1.2 holds, not the printed `exp ((h/2) ∑ c_ij H_i ⊗ H_j)`. -/
noncomputable def rMatrix (hC : C.IsFiniteType) (w : List I) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  rMatrix.quasi k C t w * ↑(diagonalPart k C t hC)⁻¹

/-- The term `F_n ⊗̂ E_n` of the quasi-R-matrix of `UhB k C t` along a word `w`, for a family `n`
of natural numbers indexed by the positions of `w`:

* `F_n` is the product, from the last position `r` of `w` to the first, of
  `(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} • F_r^{(n_r)}`, with the divided powers at `v_r`;
* `E_n` is the product, in the same order, of `(v_r - v_r⁻¹)^{n_r} • E_r^{n_r}`.

Here `v = e^{t h}`, `v_r = v ^ d_i` for the letter `i` at position `r`, and `E_r`, `F_r` are the
root vectors `posRootVector k C t w r` and `negRootVector k C t w r` of `w`, formed with the
braid operators at `v` and the elements `K_i`. -/
noncomputable def quasiRMatrixOp.term (w : List I) (n : Fin w.length → ℕ) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.tmul k
    (List.ofFn fun r : Fin w.length =>
      ((-1) ^ n r * (((q k t ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
        dividedPowerB (q k t ^ C.d (w.get r)) (negRootVector k C t w r) (n r)).reverse.prod
    (List.ofFn fun r : Fin w.length =>
      ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
        posRootVector k C t w r ^ n r).reverse.prod

/-- The quasi-R-matrix `Θ = ∑_n F_n ⊗̂ E_n` of the `h`-adic quantum group `UhB k C t` along a word
`w`, an element of the completed tensor square: the sum, in the `h`-adic topology, over all
families `n` of natural numbers indexed by the positions of `w`, of the terms
`quasiRMatrixOp.term k C t w n`, where

* `F_n` is the product, from the last position `r` of `w` to the first, of
  `(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} • F_r^{(n_r)}`, with the divided powers at `v_r`;
* `E_n` is the product, in the same order, of `(v_r - v_r⁻¹)^{n_r} • E_r^{n_r}`.

Here `v = e^{t h}`, `v_r = v ^ d_i` for the letter `i` at position `r`, and `E_r`, `F_r` are the
root vectors `posRootVector k C t w r` and `negRootVector k C t w r` of `w`, formed with the
braid operators at `v` and the elements `K_i`.

See more: habiro-le-unified-simple-lie p.42
See more: habiro-le-unified-simple-lie p.43
Convention: `w` is any word; Habiro and Lê's `Θ` is the case of a reduced word of the longest element, at `t = 1/2`, `v = e^{h/2}`, where `v_r` is their `v_γ`; the sum is the one chosen by `Hadic.tsum`, `0` for a family without a sum, which does not occur here: the terms tend to `0`. -/
noncomputable def quasiRMatrixOp (w : List I) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.tsum k (quasiRMatrixOp.term k C t w)

/-- The R-matrix `R = D Θ⁻¹` of Habiro and Lê for the `h`-adic quantum group `UhB k C t` of a
Cartan datum `C` of finite type, along a word `w`, an element of the completed tensor square:
the product of the diagonal part
`D = diagonalPart k C t hC = exp (t h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)`, where `(c_ij)` is the
inverse of the matrix `(d_i a_ij)`, and the inverse of the quasi-R-matrix
`Θ = quasiRMatrixOp k C t w`.

Habiro and Lê take a reduced word `w` of the longest element of the Weyl group and `t = 1/2`.
When `w` is such a word, over a field of characteristic zero and when the constant coefficient
of `t` is not zero, `R` is a universal R-matrix for the coproduct of `UhB k C t`, the one with
`Δ E_i = E_i ⊗̂ 1 + K_i ⊗̂ E_i`, `Δ F_i = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`.  Along a one-letter word `R`
is `(R'₂₁)⁻¹`, the inverse of the flip of the element `R' = rMatrix k C t hC w`.

See more: habiro-le-unified-simple-lie p.43
Convention: `w` is any word; Habiro and Lê's `R = D Θ⁻¹` is the case of a reduced word of the longest element, at `t = 1/2`, `v = e^{h/2}`; `Θ⁻¹` is `Ring.inverse`, `0` if `Θ` were no unit, which does not occur: `Θ` is `1` modulo `h`. -/
noncomputable def rMatrixOp (hC : C.IsFiniteType) (w : List I) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  ↑(diagonalPart k C t hC) * Ring.inverse (quasiRMatrixOp k C t w)

end UhB

end QuantumGroup
