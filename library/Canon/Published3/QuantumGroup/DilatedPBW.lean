/-
The rescaled PBW monomials of the De Concini–Procesi form of a quantum group.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.QuantumGroup.PBW

/-!
# The elements `(q; q)_n E^(n)` and `(q; q)_n F^(n)`

A word `w = (i_1, …, i_t)` in the simple reflections of a Cartan datum determines the root vectors
`E_r`, `F_r` of the quantum group `U` and the ordered monomials `E^(n)`, `F^(n)` in their divided
powers, for `n` in `ℕ^t`.  Let `v` be the parameter of `U` and `q_r = v ^ (2 d_r)`, with the
symmetrizer `d_r` of the letter `i_r`.  The multiples of the monomials by

`(q; q)_n = ∏ r, (1 - q_r) (1 - q_r ^ 2) ⋯ (1 - q_r ^ n_r)`

are, for a longest reduced word, the bases of the two halves of the De Concini–Procesi form of `U`.

## Main definitions

* `Published3.PBW.dilatedPosMonomial k v C w n`: the element `(q; q)_n E^(n)`.
* `Published3.PBW.dilatedNegMonomial k v C w n`: the element `(q; q)_n F^(n)`.
-/

namespace Published3

namespace PBW

open QuantumGroup

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (v : kˣ) (C : CartanDatum I)

/-- The element `(q; q)_n E^(n)` of the quantum group `U_v(𝔤)`, for a word `w = (i_1, …, i_t)` in
the simple reflections and a multi-index `n` in `ℕ^t`: the ordered monomial `E^(n)` in the divided
powers of the root vectors of `w`, multiplied by `(q; q)_n = ∏ r, (q_r; q_r)_(n r)`.  Here
`q_r = v_r ^ 2` for the parameter `v_r = v ^ d` of the root at the position `r`, where `d` is the
symmetrizer of the letter, and `(x; x)_m = (1 - x) (1 - x ^ 2) ⋯ (1 - x ^ m)`.

See more: habiro-le-unified-simple-lie p.56
Convention: any field, unit `v`, Cartan datum and word; the source has `ℂ(v)`, a simple Lie algebra and a longest reduced word; a divided power is `0` if its quantum factorial vanishes, only for `v` a root of unity. -/
noncomputable def dilatedPosMonomial (w : List I) (n : Fin w.length → ℕ) :
    Uq k v (RootDatum.rootLattice C) :=
  (∏ r, qPochhammerSelf (((v ^ C.d (w.get r)) ^ 2 : kˣ) : k) (n r)) •
    Uq.posDividedMonomial k v C w n

/-- The element `(q; q)_n F^(n)` of the quantum group `U_v(𝔤)`, for a word `w = (i_1, …, i_t)` in
the simple reflections and a multi-index `n` in `ℕ^t`: the ordered monomial `F^(n)` in the divided
powers of the root vectors of `w`, multiplied by the same scalar `(q; q)_n` as in
`dilatedPosMonomial`.

See more: habiro-le-unified-simple-lie p.56
Convention: any field, unit `v`, Cartan datum and word; the source has `ℂ(v)`, a simple Lie algebra and a longest reduced word; a divided power is `0` if its quantum factorial vanishes, only for `v` a root of unity. -/
noncomputable def dilatedNegMonomial (w : List I) (n : Fin w.length → ℕ) :
    Uq k v (RootDatum.rootLattice C) :=
  (∏ r, qPochhammerSelf (((v ^ C.d (w.get r)) ^ 2 : kˣ) : k) (n r)) •
    Uq.negDividedMonomial k v C w n

end PBW

end Published3
