/-
The elements `x_σ = f^n K_j e^m` of the quantum group over the field of rational functions.
-/
import Canon.QuantumGroup.PBW
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The elements `x_σ = f^n K_j e^m`

A word `w = (i_1, …, i_t)` in the simple reflections determines the root vectors `e_r`, `f_r` of
the quantum group `U` over `ℚ(v)`, for `r = 1, …, t`.  With the ordered monomials

`f^n = f_t^(n_t) ⋯ f_1^(n_1)`, `e^m = e_1^(m_1) ⋯ e_t^(m_t)`

in the root vectors and the elements `K_j` of the torus part, for `j` in the root lattice, the
elements `x_σ = f^n K_j e^m` are indexed by the set `S = ℕ^t × ℤ^ℓ × ℕ^t` of triples
`σ = (n, j, m)`.

## Main definition

* `QuantumGroup.Uq.pbwElement C w σ`: the element `x_σ` of the quantum group over `ℚ(v)` at the
  parameter `v`, given through `Uq.negPBWMonomial`, `Uq.K` and `Uq.posPBWMonomial`.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I]

/-- The element `x_σ = f^n K_j e^m` of the Drinfeld–Jimbo quantum group `U` of a Cartan datum
over the field `ℚ(v)` of rational functions, at the quantum parameter `v`, attached to a word
`w = (i_1, …, i_t)` in the simple reflections and to a triple `σ = (n, j, m)` of
`S = ℕ^t × ℤ^ℓ × ℕ^t`, the middle factor being the root lattice, the lattice of the integer
combinations `j = ∑ j_i α_i` of the simple roots: the product of

* `f^n = f_t^(n_t) f_(t-1)^(n_(t-1)) ⋯ f_1^(n_1)`, the powers of the root vectors
  `f_r = T_(i_1) ⋯ T_(i_(r-1)) (F_(i_r))` of `w`, in decreasing order of the position `r`;
* `K_j = K_(j_1 α_1) K_(j_2 α_2) ⋯ K_(j_ℓ α_ℓ)`, the element of the torus part of `U` at `j`;
* `e^m = e_1^(m_1) e_2^(m_2) ⋯ e_t^(m_t)`, the powers of the root vectors
  `e_r = T_(i_1) ⋯ T_(i_(r-1)) (E_(i_r))` of `w`, in increasing order of the position `r`;

where the `T_i` are Lusztig's braid automorphisms of `U`.  The three factors are
`Uq.negPBWMonomial`, `Uq.K` and `Uq.posPBWMonomial` at the parameter `v`.  For a reduced word of
the longest element of the Weyl group the elements `x_σ`, for `σ` in `S`, are a basis of `U` over
`ℚ(v)`, the elements `f^n` a basis of `U⁻` and the elements `e^m` a basis of `U⁺`.

See more: garoufalidis-le-q-holonomic p.27
Convention: positions are counted from `0`; the quantum group enters through its Cartan datum, the Cartan matrix with its symmetrizers, and its torus part is indexed by the root lattice `I →₀ ℤ`, so that `K_j` is the element `Uq.K` at `j`, equal to the product of the `K_(α_i) ^ j_i`; every Cartan datum and every word are allowed, the source takes a reduced word of the longest element of the Weyl group of a datum of finite type. -/
noncomputable def Uq.pbwElement (C : CartanDatum I) (w : List I)
    (σ : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
  Uq.negPBWMonomial (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w σ.1 *
    Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) σ.2.1 *
    Uq.posPBWMonomial (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w σ.2.2

end QuantumGroup
