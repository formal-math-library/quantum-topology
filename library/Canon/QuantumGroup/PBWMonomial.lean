/-
The PBW monomials of the quantum group over the field of complex rational functions and of the
h-adic quantum group over the complex power series.
-/
import Canon.QuantumGroup.PBW
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Complex.Basic

/-!
# The PBW monomials `F^(n)` and `E^(n)`

A word `w = (i_1, …, i_t)` in the simple reflections lists the roots `γ_1, …, γ_t` of its
positions and determines the PBW root vectors `E_γ`, `F_γ`, in the quantum group `U_q` over
`ℂ(v)` and in the `h`-adic quantum group `U_h` over `ℂ⟦h⟧`, where `v = e^{h/2}`.  For a tuple
`n = (n_1, …, n_t)` of natural numbers, the PBW monomials are the products of the divided powers
of the root vectors in the order opposite to that of the positions:

`F^(n) = F_(γ_t)^(n_t) ⋯ F_(γ_1)^(n_1)`, `E^(n) = E_(γ_t)^(n_t) ⋯ E_(γ_1)^(n_1)`.

## Main definitions

* `QuantumGroup.Uq.pbwMonomials C w n`: the pair `(F^(n), E^(n))` in the quantum group over
  `ℂ(v)` at the parameter `v`, given through `Uq.negDividedMonomial` and
  `Uq.posDividedMonomial`.
* `QuantumGroup.UhB.pbwMonomials C w n`: the pair `(F^(n), E^(n))` in the `h`-adic quantum group
  over `ℂ⟦h⟧` at `v = e^{h/2}`, given through `UhB.negDividedMonomial` and
  `UhB.posDividedMonomial`.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I]

/-- The PBW monomials `F^(n)` and `E^(n)` attached to a word `w = (i_1, …, i_t)` in the simple
reflections and a tuple `n = (n_1, …, n_t)` of natural numbers, in the Drinfeld–Jimbo quantum
group `U_q` of a Cartan datum over the field `ℂ(v)` of rational functions, at the quantum
parameter `v`: the pair

`(F_(γ_t)^(n_t) F_(γ_(t-1))^(n_(t-1)) ⋯ F_(γ_1)^(n_1), E_(γ_t)^(n_t) E_(γ_(t-1))^(n_(t-1)) ⋯ E_(γ_1)^(n_1))`

of elements of `U_q`, the products of the divided powers `F_γ^(n) = F_γ ^ n / [n]_γ!` and
`E_γ^(n) = E_γ ^ n / [n]_γ!` of the PBW root vectors of `w`, with one factor for each position
of `w`, multiplied in the order opposite to that of the positions.  Here `γ_r` is the root
`s_(i_1) ⋯ s_(i_(r-1)) (α_(i_r))` of the position `r`, the root vectors are
`E_(γ_r) = T_(i_1) ⋯ T_(i_(r-1)) (E_(i_r))` and `F_(γ_r) = T_(i_1) ⋯ T_(i_(r-1)) (F_(i_r))` for
Lusztig's braid automorphisms `T_i`, and `[n]_γ!` is the quantum factorial at `v_γ = v ^ d`,
where `d` is the symmetrizer of the letter of `w` at the position of `γ`.  The two components
are `Uq.negDividedMonomial` and `Uq.posDividedMonomial` at the parameter `v`.  For a reduced
word of the longest element of the Weyl group, in finite type, the roots `γ_r` are the positive
roots and the elements `E^(n)`, respectively `F^(n)`, are a basis of the positive, respectively
negative, part of `U_q`.

See more: habiro-le-unified-simple-lie p.42
Convention: positions are counted from `0`; the Lie algebra enters through its Cartan datum, the Cartan matrix with its symmetrizers, and the torus part of `U_q` is indexed by the root lattice; every Cartan datum and every word are allowed, the source takes a simple Lie algebra and a reduced word of the longest element; the quantum factorial of `γ_r` is taken at `v ^ d i` for the letter `i` at the position `r`, which is `v ^ ((γ_r, γ_r) / 2)` by Weyl invariance, and it never vanishes, `v` being no root of unity; the monomials of the `h`-adic algebra `U_h` are `UhB.pbwMonomials`. -/
noncomputable def Uq.pbwMonomials (C : CartanDatum I) (w : List I) (n : Fin w.length → ℕ) :
    Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) ×
      Uq (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
  (Uq.negDividedMonomial (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w n,
    Uq.posDividedMonomial (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w n)

/-- The PBW monomials `F^(n)` and `E^(n)` attached to a word `w = (i_1, …, i_t)` in the simple
reflections and a tuple `n = (n_1, …, n_t)` of natural numbers, in the `h`-adic quantum group
`U_h` of a Cartan datum over the ring `ℂ⟦h⟧` of power series, in which `v = e^{h/2}`: the pair

`(F_(γ_t)^(n_t) F_(γ_(t-1))^(n_(t-1)) ⋯ F_(γ_1)^(n_1), E_(γ_t)^(n_t) E_(γ_(t-1))^(n_(t-1)) ⋯ E_(γ_1)^(n_1))`

of elements of `U_h`, the products of the divided powers `F_γ^(n) = F_γ ^ n / [n]_γ!` and
`E_γ^(n) = E_γ ^ n / [n]_γ!` of the PBW root vectors of `w` in `U_h`, with one factor for each
position of `w`, multiplied in the order opposite to that of the positions.  Here `γ_r` is the
root `s_(i_1) ⋯ s_(i_(r-1)) (α_(i_r))` of the position `r`, the root vectors are
`E_(γ_r) = T_(i_1) ⋯ T_(i_(r-1)) (E_(i_r))` and `F_(γ_r) = T_(i_1) ⋯ T_(i_(r-1)) (F_(i_r))` for
Lusztig's braid automorphisms `T_i` of `U_h`, and `[n]_γ!` is the quantum factorial at
`v_γ = v ^ d`, where `d` is the symmetrizer of the letter of `w` at the position of `γ`.  The
two components are `UhB.negDividedMonomial` and `UhB.posDividedMonomial` at the parameter
`t = 1/2` of the algebra `UhB ℂ C t`, whose quantum parameter is `e^{t h}`.  For a reduced word
of the longest element of the Weyl group, in finite type, the elements `F^(m) K_m H^k E^(n)`,
with the monomials `H^k` in the Cartan elements, are a topological basis of `U_h`.

See more: habiro-le-unified-simple-lie p.42
Convention: positions are counted from `0`; the Lie algebra enters through its Cartan datum, the Cartan matrix with its symmetrizers; every Cartan datum and every word are allowed, the source takes a simple Lie algebra and a reduced word of the longest element; the variable `h` is the variable `X` of the power series and `v = e^{h/2}` is the unit `UhB.q ℂ (PowerSeries.C (1 / 2))`; the quantum factorial of `γ_r` is taken at `v ^ d i` for the letter `i` at the position `r`, which is `v ^ ((γ_r, γ_r) / 2)` by Weyl invariance, and it is a unit of `ℂ⟦h⟧`; the monomials of the algebra `U_q` over `ℂ(v)` are `Uq.pbwMonomials`. -/
noncomputable def UhB.pbwMonomials (C : CartanDatum I) (w : List I) (n : Fin w.length → ℕ) :
    UhB ℂ C (PowerSeries.C (1 / 2)) × UhB ℂ C (PowerSeries.C (1 / 2)) :=
  (UhB.negDividedMonomial ℂ C (PowerSeries.C (1 / 2)) w n,
    UhB.posDividedMonomial ℂ C (PowerSeries.C (1 / 2)) w n)

end QuantumGroup
