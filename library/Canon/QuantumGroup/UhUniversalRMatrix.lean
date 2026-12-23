/-
The quasi-R-matrix and the universal R-matrix of the h-adic quantum group at `v = e^{h/2}`.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.RootSystem.ReducedWord

/-!
# The universal R-matrix `R = D Θ⁻¹` at `v = e^{h/2}`

Habiro and Lê work in the `h`-adic quantum group in which `v = e^{h/2}` and
`K_α = e^{h H_α / 2}`.  In the algebra `QuantumGroup.UhB k C t`, where `q = e^{t h}` and
`K_i = e^{t h d_i H_i}`, this is the parameter `t = 1/2`, with `H_α = d_i • H_i` for the simple
root `α = α_i`.  This file names, at that parameter, the quasi-R-matrix `Θ` and the universal
R-matrix `R = D Θ⁻¹` along a longest reduced word of a Cartan datum, two elements of the
completed tensor square.

## Main definitions

* `QuantumGroup.UhB.halfParameter k`: the constant power series `1/2`.
* `QuantumGroup.UhB.quasiRMatrix k C w`: the quasi-R-matrix `Θ` along the longest reduced word
  `w`.
* `QuantumGroup.UhB.universalRMatrix k C hC w`: the universal R-matrix `R = D Θ⁻¹` along `w`.
-/

namespace QuantumGroup

open PowerSeries

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The constant power series `1/2` of `k⟦X⟧`, for a commutative `ℚ`-algebra `k`: the parameter
`t` of `UhB k C t` at which `q = e^{t h}` is the element `v = e^{h/2}` of Habiro and Lê and
`K_i = e^{t h d_i H_i}` is their `K_α = e^{h H_α / 2}`, where `H_α = d_i • H_i`. -/
noncomputable def halfParameter : k⟦X⟧ :=
  PowerSeries.C (algebraMap ℚ k (1 / 2))

omit [Fintype I] in
/-- The quasi-R-matrix `Θ = ∑_n F_n ⊗̂ E_n` of the `h`-adic quantum group at `v = e^{h/2}`, the
algebra `UhB k C (halfParameter k)`, along a longest reduced word `w` of the Cartan datum `C`:
an element of the completed tensor square.  The positions of `w` list the positive roots, each
once.  The sum, taken in the `h`-adic topology, runs over the families `n` of natural numbers
indexed by the positions of `w`, and

* `F_n` is the product, from the last position `r` of `w` to the first, of
  `(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} • F_r^{(n_r)}`, with the divided powers at `v_r`;
* `E_n` is the product, in the same order, of `(v_r - v_r⁻¹)^{n_r} • E_r^{n_r}`.

Here `v_r = v ^ d_i` for the letter `i` at the position `r`, and `E_r`, `F_r` are the root
vectors `posRootVector` and `negRootVector` of `w` at that position, formed with the braid
operators.

See more: habiro-le-unified-simple-lie p.42
See more: habiro-le-unified-simple-lie p.43
See more: habiro-le-unified-simple-lie p.42
See more: habiro-le-unified-simple-lie p.43
Convention: `w` is a longest reduced word, as in the source; a Cartan datum has one exactly when it is of finite type, it need not be simple, and `k` is any commutative `ℚ`-algebra, where the source has `ℂ`; `H_α` is `d_i • H_i`; the sum is `Hadic.tsum`, whose default `0` is not taken: the terms tend to `0`. -/
noncomputable def quasiRMatrix (w : {w : List I // C.IsLongestWord w}) :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) :=
  Hadic.tsum k fun n : Fin (w : List I).length → ℕ =>
    Hadic.tmul k
      (List.ofFn fun r : Fin (w : List I).length =>
        ((-1) ^ n r * (((q k (halfParameter k) ^ C.d ((w : List I).get r)) ^
            (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k (halfParameter k) ^ C.d ((w : List I).get r))
            (negRootVector k C (halfParameter k) w r) (n r)).reverse.prod
      (List.ofFn fun r : Fin (w : List I).length =>
        ((((q k (halfParameter k) ^ C.d ((w : List I).get r) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k (halfParameter k) ^ C.d ((w : List I).get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
          posRootVector k C (halfParameter k) w r ^ n r).reverse.prod

/-- The universal R-matrix `R = D Θ⁻¹` of the `h`-adic quantum group at `v = e^{h/2}`, the algebra
`UhB k C (halfParameter k)` of a Cartan datum `C` of finite type, along a longest reduced word
`w`: an element of the completed tensor square.  It is the product of

* the Cartan part `D = exp ((h/2) • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)`, where `(c_ij)` is the
  inverse of the matrix `(d_i a_ij)` of the inner products of the simple roots, and
* the inverse of the quasi-R-matrix `Θ = quasiRMatrix k C w`.

It is invertible, its inverse is `Θ D⁻¹`, and it is a universal R-matrix for the coproduct of
the algebra.

See more: habiro-le-unified-simple-lie p.43
See more: habiro-le-unified-simple-lie p.43
Convention: with `H_α = d_i • H_i` for the simple root `α = α_i`, the source's `H̆_α / d_α` is `∑_j c_ij d_j • H_j`, and its exponent `(h/2) ∑_α H_α ⊗ H̆_α / d_α` is the one above; `Θ` is taken along the longest reduced word `w` that the source fixes; `Θ⁻¹` is `Ring.inverse`, `0` if `Θ` were no unit: it is one. -/
noncomputable def universalRMatrix (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)) :=
  ↑(diagonalPart k C (halfParameter k) hC) * Ring.inverse (quasiRMatrix k C w)

end UhB

end QuantumGroup
