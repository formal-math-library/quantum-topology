/-
Ordered monomials in the root vectors of a word: the members of the PBW families.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn
import Canon.QuantumGroup.RootVector
import Canon.QuantumGroup.DividedPower

/-!
# Ordered monomials in root vectors

Let `w` be a word of length `t` in the index set of a Cartan datum, with root vectors `e_r` and
`f_r` in a quantized enveloping algebra (`r` counted from `0`).  The Poincaré–Birkhoff–Witt
bases consist of ordered monomials in these root vectors; two normalisations occur in the
sources.

## Main definitions

* `QuantumGroup.Uq.posPBWMonomial k q C w m`: `e_0 ^ m_0 * e_1 ^ m_1 * ⋯ * e_(t-1) ^ m_(t-1)`, in
  increasing order, and `QuantumGroup.Uq.negPBWMonomial k q C w n`:
  `f_(t-1) ^ n_(t-1) * ⋯ * f_1 ^ n_1 * f_0 ^ n_0`, in decreasing order, in `U_q(𝔤)`
  (Garoufalidis–Lê).
* `QuantumGroup.Uq.posDividedMonomial`, `QuantumGroup.Uq.negDividedMonomial`: the products, in
  decreasing order, of the quantum divided powers of the `e_r` and of the `f_r` in `U_q(𝔤)`, and
  `QuantumGroup.UhB.posDividedMonomial`, `QuantumGroup.UhB.negDividedMonomial`: the same products
  in the `h`-adic algebra `U_h(𝔤)` (Habiro–Lê).
* `QuantumGroup.pbwMonomialE`, `QuantumGroup.pbwMonomialF`, `QuantumGroup.pbwDividedE`,
  `QuantumGroup.pbwDividedF`: the same four products for the values `rootVectorE`, `rootVectorF`
  of the root vectors at four families of elements of any algebra; the monomials of `U_q(𝔤)` and
  of `U_h(𝔤)` are their values at the generators.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I]

section Families

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The product `e_0 ^ m_0 * e_1 ^ m_1 * ⋯ * e_(t-1) ^ m_(t-1)`, in increasing order of the
position `r`, of the powers of the values `e_r = rootVectorE v C e f g ginv w r` of the root
vectors of a word `w` of length `t` at four families of elements of an algebra. -/
noncomputable def pbwMonomialE (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B) (w : List I)
    (m : Fin w.length → ℕ) : B :=
  (List.ofFn fun r =>
    rootVectorE v C (e := e) (f := f) (g := g) (ginv := ginv) w r ^ m r).prod

/-- The product `f_(t-1) ^ n_(t-1) * ⋯ * f_1 ^ n_1 * f_0 ^ n_0`, in decreasing order of the
position `r`, of the powers of the values `f_r = rootVectorF v C e f g ginv w r` of the root
vectors of a word `w` of length `t` at four families of elements of an algebra. -/
noncomputable def pbwMonomialF (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B) (w : List I)
    (n : Fin w.length → ℕ) : B :=
  (List.ofFn fun r =>
    rootVectorF v C (e := e) (f := f) (g := g) (ginv := ginv) w r ^ n r).reverse.prod

/-- The product, in decreasing order of the position `r`, of the quantum divided powers
`e_r ^ n_r / [n_r]!` of the values `e_r = rootVectorE v C e f g ginv w r` of the root vectors of
a word `w` at four families of elements of an algebra, the quantum factorial being taken at
`v ^ d i` for the letter `i` of `w` at position `r`. -/
noncomputable def pbwDividedE (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B) (w : List I)
    (n : Fin w.length → ℕ) : B :=
  (List.ofFn fun r =>
    dividedPowerB (v ^ C.d (w.get r))
      (rootVectorE v C (e := e) (f := f) (g := g) (ginv := ginv) w r) (n r)).reverse.prod

/-- The product, in decreasing order of the position `r`, of the quantum divided powers
`f_r ^ m_r / [m_r]!` of the values `f_r = rootVectorF v C e f g ginv w r` of the root vectors of
a word `w` at four families of elements of an algebra, the quantum factorial being taken at
`v ^ d i` for the letter `i` of `w` at position `r`. -/
noncomputable def pbwDividedF (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B) (w : List I)
    (m : Fin w.length → ℕ) : B :=
  (List.ofFn fun r =>
    dividedPowerB (v ^ C.d (w.get r))
      (rootVectorF v C (e := e) (f := f) (g := g) (ginv := ginv) w r) (m r)).reverse.prod

end Families

/-- The ordered monomial `e^m = e_1^(m_1) e_2^(m_2) ⋯ e_t^(m_t)` of `U_q(𝔤)` in the root vectors
`e_r = Uq.posRootVector k q C w r` of a word `w` of length `t`: the product of the powers
`e_r ^ m r` in increasing order of the position `r`.

See more: garoufalidis-le-q-holonomic p.27
Convention: defined for every word, as the root vectors are; the source takes a reduced word of the longest element of the Weyl group; positions are counted from `0`. -/
noncomputable def Uq.posPBWMonomial (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (m : Fin w.length → ℕ) : Uq k q (RootDatum.rootLattice C) :=
  (List.ofFn fun r => Uq.posRootVector k q C w r ^ m r).prod

/-- The ordered monomial `f^n = f_t^(n_t) ⋯ f_2^(n_2) f_1^(n_1)` of `U_q(𝔤)` in the root vectors
`f_r = Uq.negRootVector k q C w r` of a word `w` of length `t`: the product of the powers
`f_r ^ n r` in decreasing order of the position `r`.

See more: garoufalidis-le-q-holonomic p.27
Convention: defined for every word, as the root vectors are; the source takes a reduced word of the longest element of the Weyl group; positions are counted from `0`. -/
noncomputable def Uq.negPBWMonomial (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (n : Fin w.length → ℕ) : Uq k q (RootDatum.rootLattice C) :=
  (List.ofFn fun r => Uq.negRootVector k q C w r ^ n r).reverse.prod

/-- The ordered monomial `E^(n) = E_(γ_t)^((n_t)) ⋯ E_(γ_2)^((n_2)) E_(γ_1)^((n_1))` of `U_q(𝔤)`
in the divided powers of the root vectors `E_(γ_r) = Uq.posRootVector k q C w r` of a word `w` of
length `t`: the product, in decreasing order of the position `r`, of the quantum divided powers
`E_(γ_r) ^ n_r / [n_r]!` taken at `q ^ d`, where `d` is the symmetrizer of the letter of `w` at
position `r`.

See more: habiro-le-unified-simple-lie p.42
Convention: the quantum factorial of `γ_r` is taken at `q ^ d i`, `i` the letter at position `r`, which is `q ^ ((γ_r, γ_r) / 2)` by Weyl invariance; a divided power is `0` if its quantum factorial vanishes, only for `q` a root of unity; any word is allowed, the source takes a longest reduced one. -/
noncomputable def Uq.posDividedMonomial (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (n : Fin w.length → ℕ) : Uq k q (RootDatum.rootLattice C) :=
  (List.ofFn fun r =>
    dividedPowerB (q ^ C.d (w.get r)) (Uq.posRootVector k q C w r) (n r)).reverse.prod

/-- The ordered monomial `F^(m) = F_(γ_t)^((m_t)) ⋯ F_(γ_2)^((m_2)) F_(γ_1)^((m_1))` of `U_q(𝔤)`
in the divided powers of the root vectors `F_(γ_r) = Uq.negRootVector k q C w r` of a word `w` of
length `t`: the product, in decreasing order of the position `r`, of the quantum divided powers
`F_(γ_r) ^ m_r / [m_r]!` taken at `q ^ d`, where `d` is the symmetrizer of the letter of `w` at
position `r`.

See more: habiro-le-unified-simple-lie p.42
Convention: the quantum factorial of `γ_r` is taken at `q ^ d i`, `i` the letter at position `r`, which is `q ^ ((γ_r, γ_r) / 2)` by Weyl invariance; a divided power is `0` if its quantum factorial vanishes, only for `q` a root of unity; any word is allowed, the source takes a longest reduced one. -/
noncomputable def Uq.negDividedMonomial (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (m : Fin w.length → ℕ) : Uq k q (RootDatum.rootLattice C) :=
  (List.ofFn fun r =>
    dividedPowerB (q ^ C.d (w.get r)) (Uq.negRootVector k q C w r) (m r)).reverse.prod

/-- The ordered monomial `E^(n) = E_(γ_t)^((n_t)) ⋯ E_(γ_2)^((n_2)) E_(γ_1)^((n_1))` of the
`h`-adic algebra `U_h(𝔤)` in the divided powers of the root vectors
`E_(γ_r) = UhB.posRootVector k C t w r` of a word `w` of length `t`: the product, in decreasing
order of the position `r`, of the quantum divided powers `E_(γ_r) ^ n_r / [n_r]!` taken at
`v ^ d`, where `v = e^{t h}` is the parameter of the algebra and `d` is the symmetrizer of the
letter of `w` at position `r`.

See more: habiro-le-unified-simple-lie p.42
Convention: the quantum factorial of `γ_r` is taken at `v ^ d i`, `i` the letter at position `r`, which is `v ^ ((γ_r, γ_r) / 2)`; it is a unit, so the default `0` of a divided power is never reached; the source's `v = e^{h/2}` is `t = 1/2`; any word is allowed, the source takes a longest reduced one. -/
noncomputable def UhB.posDividedMonomial (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (t : PowerSeries k) (w : List I) (n : Fin w.length → ℕ) : UhB k C t :=
  (List.ofFn fun r =>
    dividedPowerB (UhB.q k t ^ C.d (w.get r)) (UhB.posRootVector k C t w r) (n r)).reverse.prod

/-- The ordered monomial `F^(m) = F_(γ_t)^((m_t)) ⋯ F_(γ_2)^((m_2)) F_(γ_1)^((m_1))` of the
`h`-adic algebra `U_h(𝔤)` in the divided powers of the root vectors
`F_(γ_r) = UhB.negRootVector k C t w r` of a word `w` of length `t`: the product, in decreasing
order of the position `r`, of the quantum divided powers `F_(γ_r) ^ m_r / [m_r]!` taken at
`v ^ d`, where `v = e^{t h}` is the parameter of the algebra and `d` is the symmetrizer of the
letter of `w` at position `r`.

See more: habiro-le-unified-simple-lie p.42
Convention: the quantum factorial of `γ_r` is taken at `v ^ d i`, `i` the letter at position `r`, which is `v ^ ((γ_r, γ_r) / 2)`; it is a unit, so the default `0` of a divided power is never reached; the source's `v = e^{h/2}` is `t = 1/2`; any word is allowed, the source takes a longest reduced one. -/
noncomputable def UhB.negDividedMonomial (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (t : PowerSeries k) (w : List I) (m : Fin w.length → ℕ) : UhB k C t :=
  (List.ofFn fun r =>
    dividedPowerB (UhB.q k t ^ C.d (w.get r)) (UhB.negRootVector k C t w r) (m r)).reverse.prod

end QuantumGroup
