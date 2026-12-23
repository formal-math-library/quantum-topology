import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable section

namespace LinearMap

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- A linear map `D : A → A` is an `(id, σ)`-derivation (skew derivation) for an algebra
endomorphism `σ` of `A`: `D(xy) = x D(y) + D(x) σ(y)` for all `x, y ∈ A`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.2, unnumbered.
Catalogue: rt-def-skew-derivation. -/
def IsSkewDerivation (σ : A →ₐ[R] A) (D : A →ₗ[R] A) : Prop :=
  ∀ x y : A, D (x * y) = x * D y + D x * σ y

end LinearMap

namespace FominKirillov

/-- The transpositions `(ij)` of `S_n`, `0 ≤ i < j < n`, indexing the generators of `E_n`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 31, prose.
Catalogue: rt-def-fomin-kirillov-algebra. -/
abbrev Transposition (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The generator `x_(ij) = ι(single (ij) 1)` of the tensor algebra `T(V)`, `V = k^{(T)}`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 31, prose.
Catalogue: rt-def-fomin-kirillov-algebra. -/
def gen (i j : Fin n) (h : i < j) : TensorAlgebra k (Transposition n →₀ k) :=
  TensorAlgebra.ι k (Finsupp.single ⟨(i, j), h⟩ 1)

variable (n) in
/-- The quadratic relations (3.21)–(3.23) of `E_n` in `T(V)`: `x_(ij)² = 0`;
`x_(ij) x_(kl) - x_(kl) x_(ij) = 0` if `{i,j} ∩ {k,l} = ∅`; and for `i < j < l`,
`x_(ij) x_(jl) - x_(jl) x_(il) - x_(il) x_(ij) = 0`,
`x_(jl) x_(ij) - x_(il) x_(jl) - x_(ij) x_(il) = 0`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 31, prose.
Catalogue: rt-def-fomin-kirillov-algebra. -/
def relations : Set (TensorAlgebra k (Transposition n →₀ k)) :=
  {r | ∃ (i j : Fin n) (h : i < j), r = gen k i j h * gen k i j h} ∪
  {r | ∃ (i j i' j' : Fin n) (h : i < j) (h' : i' < j'),
    i ≠ i' ∧ i ≠ j' ∧ j ≠ i' ∧ j ≠ j' ∧
      r = gen k i j h * gen k i' j' h' - gen k i' j' h' * gen k i j h} ∪
  {r | ∃ (i j l : Fin n) (hij : i < j) (hjl : j < l),
    r = gen k i j hij * gen k j l hjl - gen k j l hjl * gen k i l (hij.trans hjl) -
        gen k i l (hij.trans hjl) * gen k i j hij ∨
      r = gen k j l hjl * gen k i j hij - gen k i l (hij.trans hjl) * gen k j l hjl -
        gen k i j hij * gen k i l (hij.trans hjl)}

variable (n) in
/-- The defining ideal of `E_n`: the two-sided ideal of `T(V)` spanned by the relations
(3.21)–(3.23).
See more: andruskiewitsch-schneider-pointed-hopf, p. 31, prose.
Catalogue: rt-def-fomin-kirillov-algebra. -/
def ideal : TwoSidedIdeal (TensorAlgebra k (Transposition n →₀ k)) :=
  TwoSidedIdeal.span (relations k n)

end FominKirillov

/-- The Fomin–Kirillov algebra `E_n = T(V)/I`, with generators `x_(ij)`. It is the quotient
of the tensor algebra on the free module over the transpositions of `n` by the ideal
`FominKirillov.ideal k n`, built from the relations `FominKirillov.relations`
(cf. (3.21)–(3.23) and 3.14 of the source).
See more: andruskiewitsch-schneider-pointed-hopf, p. 31.
Catalogue: rt-def-fomin-kirillov-algebra. -/
abbrev FominKirillovAlgebra (k : Type*) [CommRing k] (n : ℕ) :=
  RingQuot fun x y : TensorAlgebra k (FominKirillov.Transposition n →₀ k) =>
    x ∈ FominKirillov.ideal k n ∧ y = 0

namespace FominKirillovAlgebra

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The quotient map `T(V) → E_n`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 31, prose.
Catalogue: rt-def-fomin-kirillov-algebra. -/
def mk : TensorAlgebra k (FominKirillov.Transposition n →₀ k) →ₐ[k] FominKirillovAlgebra k n :=
  RingQuot.mkAlgHom k _

/-- The generator `x_(ij)` of `E_n`, `i < j`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 31, prose.
Catalogue: rt-def-fomin-kirillov-algebra. -/
def x (i j : Fin n) (h : i < j) : FominKirillovAlgebra k n :=
  mk k (FominKirillov.gen k i j h)

end FominKirillovAlgebra

end
