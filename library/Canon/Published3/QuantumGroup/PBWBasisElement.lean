/-
The members of the Poincaré–Birkhoff–Witt bases of a quantum group and of its even part.
-/
import Canon.QuantumGroup.PBW
import Canon.QuantumGroup.PBWCartan

/-!
# The elements `F^(m) K_m K_γ E^(n)` and `F^(m) K_m K_γ ^ 2 E^(n)`

A word `w = (i_1, …, i_t)` in the simple reflections of a Cartan datum determines the root vectors
`E_(γ_r)` and `F_(γ_r)` of the quantum group `U_q(𝔤)`, for the roots `γ_1, …, γ_t` of the word.
For two multi-indices `m`, `n` in `ℕ^t` and an element `γ` of the root lattice, the ordered
monomials `F^(m)` and `E^(n)` in the divided powers of the root vectors are combined with the
elements `K_m = ∏ K_(γ_r) ^ m_r` and `K_γ` of the torus part.  For a longest reduced word the first
family is a basis of `U_q(𝔤)` and the second one a basis of its even part.

## Main definitions

* `Published3.PBW.basisElement k q C w m n γ`: the element `F^(m) K_m K_γ E^(n)`.
* `Published3.PBW.evenBasisElement k q C w m n γ`: the element `F^(m) K_m K_γ ^ 2 E^(n)`.
-/

namespace Published3

namespace PBW

open QuantumGroup

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- The member `F^(m) K_m K_γ E^(n)` of the Poincaré–Birkhoff–Witt basis of the quantum group
`U_q(𝔤)` of a Cartan datum, attached to a word `w = (i_1, …, i_t)` in the simple reflections, to
multi-indices `m` and `n` in `ℕ^t` and to an element `γ` of the root lattice: the product, in this
order, of

* `F^(m) = F_(γ_t)^((m_t)) ⋯ F_(γ_1)^((m_1))`, the ordered monomial in the divided powers of the
  root vectors `F_(γ_r)` of the word;
* `K_m = ∏ K_(γ_r) ^ m_r`, formed with the same multi-index `m`;
* the element `K_γ` of the torus part;
* `E^(n) = E_(γ_t)^((n_t)) ⋯ E_(γ_1)^((n_1))`, the ordered monomial in the divided powers of the
  root vectors `E_(γ_r)` of the word.

See more: habiro-le-unified-simple-lie p.42
Convention: every field `k`, every unit `q` of `k`, every Cartan datum and every word are allowed; the source takes the rational functions in `v` over the complex numbers with `q = v`, a simple Lie algebra and a longest reduced word. -/
noncomputable def basisElement (w : List I) (m n : Fin w.length → ℕ) (γ : I →₀ ℤ) :
    Uq k q (RootDatum.rootLattice C) :=
  Uq.negDividedMonomial k q C w m * Uq.pbwCartan k q C w m *
    Uq.K k q (RootDatum.rootLattice C) γ * Uq.posDividedMonomial k q C w n

/-- The member `F^(m) K_m K_γ ^ 2 E^(n)` of the Poincaré–Birkhoff–Witt basis of the even part of
the quantum group `U_q(𝔤)`, attached to a word `w = (i_1, …, i_t)` in the simple reflections, to
multi-indices `m` and `n` in `ℕ^t` and to an element `γ` of the root lattice: the product of the
same four factors as in `basisElement`, with the square of `K_γ` in the place of `K_γ`.

See more: habiro-le-unified-simple-lie p.42
Convention: every field `k`, every unit `q` of `k`, every Cartan datum and every word are allowed; the source takes the rational functions in `v` over the complex numbers with `q = v`, a simple Lie algebra and a longest reduced word. -/
noncomputable def evenBasisElement (w : List I) (m n : Fin w.length → ℕ) (γ : I →₀ ℤ) :
    Uq k q (RootDatum.rootLattice C) :=
  Uq.negDividedMonomial k q C w m * Uq.pbwCartan k q C w m *
    Uq.K k q (RootDatum.rootLattice C) γ ^ 2 * Uq.posDividedMonomial k q C w n

end PBW

end Published3
