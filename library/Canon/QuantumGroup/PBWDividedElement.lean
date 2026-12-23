/-
The elements `e^ev(n)` and `e(n, δ)` of the quantum group over a field of rational functions.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.QuantumGroup.CartanQ
import Canon.QuantumGroup.PBW
import Canon.QuantumGroup.PBWCartan

/-!
# The elements `e^ev(n)` and `e(n, δ)`

Let `U` be the quantum group of a Cartan datum over the field `k(v)` of rational functions, at
the quantum parameter `v`, with torus part indexed by the root lattice.  A word
`w = (i_1, …, i_t)` in the simple reflections determines the roots `γ_1, …, γ_t` and the root
vectors `E_(γ_r)`, `F_(γ_r)` of `U`.  Habiro and Lê combine

* the ordered monomials `F^(m)` and `E^(m)` in the divided powers of the root vectors,
* the elements `K_m = ∏ K_(γ_r) ^ m_r` of the torus part, and
* the elements `Q^ev(n)` and `Q(n, δ)` of the Cartan part, which are Laurent polynomials in the
  generators `K_j = K_(α_j)` over `k(v)`,

into the elements `e^ev(n) = F^(n₁) K_(n₁) Q^ev(n₂) E^(n₃)` and
`e(n, δ) = F^(n₁) K_(n₁) Q(n₂, δ) E^(n₃)`, for `n = (n₁, n₂, n₃)` in `ℕ^t × ℕ^ℓ × ℕ^t` and `δ` in
`{0, 1}^ℓ`.

## Main definitions

* `QuantumGroup.Uq.ofLaurent k q C`: the algebra map from the Laurent polynomials in the `K_j`
  to the quantum group.
* `QuantumGroup.Uq.pbwDividedElementEv k C w n`: the element `e^ev(n)`.
* `QuantumGroup.Uq.pbwDividedElement k C w n δ`: the element `e(n, δ)`.
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k]

/-- The multiplicative map from the group `I → ℤ` of exponent vectors to the quantum group with
torus part indexed by the root lattice: the vector `μ` goes to `K_μ`, the element `Uq.K` at the
element `∑ μ_j α_j` of the root lattice. -/
noncomputable def Uq.laurentMonomial (q : kˣ) (C : CartanDatum I) :
    Multiplicative (I → ℤ) →* Uq k q (RootDatum.rootLattice C) where
  toFun μ :=
    Uq.K k q (RootDatum.rootLattice C) ((Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm μ.toAdd)
  map_one' := by rw [toAdd_one, map_zero, Uq.K_zero]
  map_mul' μ ν := by rw [toAdd_mul, map_add, Uq.K_mul_K]

/-- The algebra map from the Laurent polynomials in the Cartan generators `K_j`, `j ∈ I`, over
a field `k` to the quantum group over `k` at `q` with torus part indexed by the root lattice.
The Laurent polynomial algebra is the group algebra of `I → ℤ` over `k`, and the basis element of
a vector `μ` goes to `K_μ = ∏ K_(α_j) ^ μ_j`, the element `Uq.K` at `∑ μ_j α_j`. -/
noncomputable def Uq.ofLaurent (q : kˣ) (C : CartanDatum I) :
    AddMonoidAlgebra k (I → ℤ) →ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  AddMonoidAlgebra.lift k (Uq k q (RootDatum.rootLattice C)) (I → ℤ) (Uq.laurentMonomial k q C)

/-- The element `e^ev(n) = F^(n₁) K_(n₁) Q^ev(n₂) E^(n₃)` of the Drinfeld–Jimbo quantum group `U`
of a Cartan datum over the field `k(v)` of rational functions, at the quantum parameter `v`,
attached to a word `w = (i_1, …, i_t)` in the simple reflections and to a triple
`n = (n₁, n₂, n₃)` of `ℕ^t × ℕ^ℓ × ℕ^t`, the middle factor being indexed by the simple roots: the
product, in this order, of

* `F^(n₁) = F_(γ_t)^((n₁)_t) ⋯ F_(γ_1)^((n₁)_1)`, the ordered monomial `Uq.negDividedMonomial` in
  the divided powers of the root vectors `F_(γ_r)` of `w`, in decreasing order of the
  position `r`;
* `K_(n₁) = ∏ K_(γ_r) ^ (n₁)_r`, the element `Uq.pbwCartan` of the torus part of `U`, where
  `γ_r` is the root of the position `r` of `w`;
* `Q^ev(n₂)`, the image in `U` of the Laurent polynomial `HabiroLe.cartanQEv` in the generators
  `K_j = K_(α_j)`, formed with `q_j = v ^ (2 d_j)` for the symmetrizers `d_j` of the datum;
* `E^(n₃) = E_(γ_t)^((n₃)_t) ⋯ E_(γ_1)^((n₃)_1)`, the ordered monomial `Uq.posDividedMonomial` in
  the divided powers of the root vectors `E_(γ_r)` of `w`, in decreasing order of the
  position `r`.

The element `K_(n₁)` is `K` at `∑ (n₁)_r γ_r`, minus the degree of `F^(n₁)`.

See more: habiro-le-unified-simple-lie p.57
See more: habiro-le-unified-simple-lie p.42
See more: habiro-le-unified-simple-lie p.57
Convention: positions of the word are counted from `0`; the quantum group enters through its Cartan datum and its torus part is indexed by the root lattice, so `K_j = K_(α_j)`; every field `k`, every Cartan datum on a finite index set and every word are allowed, the source takes the complex numbers, a simple Lie algebra and a longest reduced word. -/
noncomputable def Uq.pbwDividedElementEv (C : CartanDatum I) (w : List I)
    (n : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) :
    Uq (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
  Uq.negDividedMonomial (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w n.1 *
      Uq.pbwCartan (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w n.1 *
      Uq.ofLaurent (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C
        (HabiroLe.cartanQEv k C.d n.2.1) *
    Uq.posDividedMonomial (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w n.2.2

/-- The element `e(n, δ) = F^(n₁) K_(n₁) Q(n₂, δ) E^(n₃)` of the Drinfeld–Jimbo quantum group `U`
of a Cartan datum over the field `k(v)` of rational functions, at the quantum parameter `v`,
attached to a word `w = (i_1, …, i_t)` in the simple reflections, to a triple `n = (n₁, n₂, n₃)`
of `ℕ^t × ℕ^ℓ × ℕ^t` and to a tuple `δ` of `{0, 1}^ℓ`, the factors `ℕ^ℓ` and `{0, 1}^ℓ` being
indexed by the simple roots: the product, in this order, of

* `F^(n₁) = F_(γ_t)^((n₁)_t) ⋯ F_(γ_1)^((n₁)_1)`, the ordered monomial `Uq.negDividedMonomial` in
  the divided powers of the root vectors `F_(γ_r)` of `w`, in decreasing order of the
  position `r`;
* `K_(n₁) = ∏ K_(γ_r) ^ (n₁)_r`, the element `Uq.pbwCartan` of the torus part of `U`, where
  `γ_r` is the root of the position `r` of `w`;
* `Q(n₂, δ) = Q^ev(n₂) ∏ K_j ^ δ_j`, the image in `U` of the Laurent polynomial
  `HabiroLe.cartanQ` in the generators `K_j = K_(α_j)`, formed with `q_j = v ^ (2 d_j)` for the
  symmetrizers `d_j` of the datum;
* `E^(n₃) = E_(γ_t)^((n₃)_t) ⋯ E_(γ_1)^((n₃)_1)`, the ordered monomial `Uq.posDividedMonomial` in
  the divided powers of the root vectors `E_(γ_r)` of `w`, in decreasing order of the
  position `r`.

It differs from `e^ev(n)`, the element `Uq.pbwDividedElementEv`, in the third factor only.

See more: habiro-le-unified-simple-lie p.57
See more: habiro-le-unified-simple-lie p.42
See more: habiro-le-unified-simple-lie p.57
Convention: positions of the word are counted from `0`; the quantum group enters through its Cartan datum and its torus part is indexed by the root lattice, so `K_j = K_(α_j)`; every field `k`, every Cartan datum on a finite index set and every word are allowed, the source takes the complex numbers, a simple Lie algebra and a longest reduced word. -/
noncomputable def Uq.pbwDividedElement (C : CartanDatum I) (w : List I)
    (n : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) (δ : I → Fin 2) :
    Uq (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
  Uq.negDividedMonomial (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w n.1 *
      Uq.pbwCartan (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w n.1 *
      Uq.ofLaurent (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C
        (HabiroLe.cartanQ k C.d n.2.1 δ) *
    Uq.posDividedMonomial (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w n.2.2

end QuantumGroup
