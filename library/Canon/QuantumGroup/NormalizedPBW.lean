/-
The normalized PBW monomials of the h-adic quantum group.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Canon.QuantumGroup.PBW

/-!
# The normalized PBW monomials `E_n` and `F_n` of `U_h(𝔤)`

Let `w` be a word of length `t` in the index set of a Cartan datum, with root vectors `E_r`, `F_r`
in the `h`-adic quantum group `UhB k C t` at `v = e^{t h}` (`r` a position of `w`), and put
`v_r = v ^ d i` for the letter `i` of `w` at `r`.  Habiro and Lê rescale the ordered monomials
`E^(n)`, `F^(n)` in the divided powers of the root vectors:

* `E_n = E^(n) · ∏_r {n_r}_r!`, where `{m}_r! = ∏_{l=1}^{m} (v_r^l - v_r^{-l})`;
* `F_n = F^(n) · ∏_r (-1)^{n_r} v_r^{-n_r (n_r - 1)/2}`.

With this normalisation the quasi-R-matrix of `U_h(𝔤)` is the sum of the `F_n ⊗̂ E_n` over all
families `n`.

## Main definitions

* `QuantumGroup.UhB.normalizedMonomials k C t w n`: the pair `(E_n, F_n)` of the two monomials.
* `QuantumGroup.UhB.normalizedPosMonomial k C t w n`: the monomial `E_n`.
* `QuantumGroup.UhB.normalizedNegMonomial k C t w n`: the monomial `F_n`.
-/

namespace QuantumGroup

open PowerSeries

namespace UhB

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The normalized PBW monomial `E_n = E^(n) · ∏_r {n_r}_r!` of the `h`-adic quantum group
`U_h(𝔤)` along a word `w`, for a family `n` of natural numbers indexed by the positions of `w`:
the ordered monomial `E^(n) = UhB.posDividedMonomial k C t w n`, the product in decreasing order
of the position `r` of the divided powers `E_r^(n_r)` of the root vectors of `w`, multiplied by
the product over the positions `r` of the factorials

`{n_r}_r! = {1}_r {2}_r ⋯ {n_r}_r`, `{m}_r = v_r^m - v_r^{-m}`,

where `v = e^{t h}` is the parameter of the algebra and `v_r = v ^ d i` for the letter `i` of `w`
at position `r`; the factorial of `0` is `1`.  Since `{m}_r! = (v_r - v_r⁻¹)^m [m]_r!`, the
element `E_n` is the product, in decreasing order of `r`, of the `(v_r - v_r⁻¹)^{n_r} E_r^{n_r}`. -/
noncomputable def normalizedPosMonomial (w : List I) (n : Fin w.length → ℕ) : UhB k C t :=
  (∏ r, ∏ m ∈ Finset.Icc 1 (n r),
      ((((q k t ^ C.d (w.get r)) ^ m : k⟦X⟧ˣ) : k⟦X⟧) -
        ((((q k t ^ C.d (w.get r)) ^ m)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) •
    posDividedMonomial k C t w n

/-- The normalized PBW monomial `F_n = F^(n) · ∏_r (-1)^{n_r} v_r^{-n_r (n_r - 1)/2}` of the
`h`-adic quantum group `U_h(𝔤)` along a word `w`, for a family `n` of natural numbers indexed by
the positions of `w`: the ordered monomial `F^(n) = UhB.negDividedMonomial k C t w n`, the product
in decreasing order of the position `r` of the divided powers `F_r^(n_r)` of the root vectors of
`w`, multiplied by the product over the positions `r` of the scalars
`(-1)^{n_r} v_r^{-n_r (n_r - 1)/2}`, where `v = e^{t h}` is the parameter of the algebra and
`v_r = v ^ d i` for the letter `i` of `w` at position `r`; the exponent `n_r (n_r - 1)/2` is the
binomial coefficient `n_r` choose `2`.  The element `F_n` is the product, in decreasing order of
`r`, of the `(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} F_r^(n_r)`. -/
noncomputable def normalizedNegMonomial (w : List I) (n : Fin w.length → ℕ) : UhB k C t :=
  (∏ r, (-1) ^ n r * (((q k t ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
    negDividedMonomial k C t w n

/-- The normalized PBW monomials `E_n` and `F_n` of the `h`-adic quantum group `U_h(𝔤)` along a
word `w`, for a family `n` of natural numbers indexed by the positions of `w`: the pair
`(E_n, F_n)` of

* `E_n = E^(n) · ∏_r {n_r}_r!`, the ordered monomial `E^(n)` in the divided powers of the root
  vectors `E_r` of `w` multiplied by the factorials `{m}_r! = ∏_{l=1}^{m} (v_r^l - v_r^{-l})`;
* `F_n = F^(n) · ∏_r (-1)^{n_r} v_r^{-n_r (n_r - 1)/2}`, the ordered monomial `F^(n)` in the
  divided powers of the root vectors `F_r` of `w` multiplied by signs and powers of the `v_r`.

Here `v = e^{t h}` is the parameter of the algebra, `v_r = v ^ d i` for the letter `i` of `w` at
position `r`, and the ordered monomials are the products in decreasing order of the position.
With these normalisations the quasi-R-matrix of `U_h(𝔤)` is the sum of the `F_n ⊗̂ E_n`.

See more: habiro-le-unified-simple-lie p.43
Convention: the source's `U_h`, with `v = e^{h/2}`, is the case `t = 1/2`; every Cartan datum and every word are allowed, the source takes the datum of a simple Lie algebra and a longest reduced word, whose positions list the positive roots `γ_r`, and then `v_r = v ^ ((γ_r, γ_r)/2)` is its `v_γ` for `γ = γ_r`; positions are counted from `0`; the exponent `n_r (n_r - 1)/2` is the binomial coefficient `n_r` choose `2`. -/
noncomputable def normalizedMonomials (w : List I) (n : Fin w.length → ℕ) :
    UhB k C t × UhB k C t :=
  (normalizedPosMonomial k C t w n, normalizedNegMonomial k C t w n)

end UhB

end QuantumGroup
