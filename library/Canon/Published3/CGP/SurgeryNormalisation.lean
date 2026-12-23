/-
The normalisation factor of a surgery presentation of a 3-manifold.
-/
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The normalisation factor of a surgery presentation

A surgery invariant of a closed oriented 3-manifold is computed from a framed link `L` in the
3-sphere on which surgery gives the manifold.  The value of the link is divided by a factor
`Δ₊^p Δ₋^s`, where `(p, s)` is the signature of the linking matrix of `L` and `Δ₊`, `Δ₋` are the
values that a component with framing `+1`, respectively `-1`, split from the rest contributes.
The quotient does not change when such a component is added or removed.

## Main definitions

* `Published3.surgeryNormalisation Δ₊ Δ₋ B`: the factor `Δ₊^p Δ₋^s` for the linking matrix `B`.
-/

namespace Published3

/-- The **normalisation factor** `Δ₊^p Δ₋^s` of a surgery presentation of a 3-manifold, for the
scalars `Δ₊` and `Δ₋` and the linking matrix `B` of the framed surgery link: `(p, s)` is the
signature of `B`, where `p` is the number of its positive eigenvalues and `s` the number of its
negative ones, both counted with multiplicity.  The invariant of Costantino, Geer and
Patureau-Mirand of a triple `(M, T, ω)` is `F'(L ∪ T)` divided by this factor.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.11
Convention: the sources' `Δ₊` and `Δ₋` are two complex constants, here any elements of a commutative monoid; a linking matrix is symmetric, and the formula is written for every square integer matrix through the real roots of its characteristic polynomial. -/
noncomputable def surgeryNormalisation {k : Type*} [CommMonoid k] (Δp Δm : k) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) : k :=
  Δp ^ (B.map (Int.cast : ℤ → ℝ)).posInertia * Δm ^ (B.map (Int.cast : ℤ → ℝ)).negInertia

end Published3
