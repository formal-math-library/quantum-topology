import Canon.Published3.Hecke.JucysMurphy
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Content vectors of representations of the Hecke algebra

The Jucys–Murphy elements commute with each other, and their eigenvalues in a representation of the
Hecke algebra are powers of the parameter.  The exponents at a common eigenvector form a content
vector.

## Main definition

* `Published2.HeckeSeminormal.IsContentVector q ρ c`: the integers `c i` are a content vector of
  `ρ`.
-/

namespace Published2.HeckeSeminormal

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}

/-- The integers `c 0, …, c (n - 1)` form a **content vector** of the representation `ρ` of the
Hecke algebra with the quadratic relation `(T - q) (T + q⁻¹) = 0`: there is a vector `v ≠ 0` such
that the Jucys–Murphy element of every strand `i` multiplies `v` by `q ^ (2 * c i)`.

See more: standard textbooks
Convention: strands are numbered from 0; exchanging `q` and `-q⁻¹`, which does not change the algebra, changes the signs of the integers. -/
def IsContentVector (q : Rˣ) (ρ : HeckeAlgebraB R ((q : R) - ↑q⁻¹) 1 n →ₐ[R] Module.End R V)
    (c : Fin n → ℤ) : Prop :=
  ∃ v ≠ 0, ∀ i, ρ (Published3.heckeJucysMurphy _ _ i) v = q ^ (2 * c i) • v

end Published2.HeckeSeminormal
