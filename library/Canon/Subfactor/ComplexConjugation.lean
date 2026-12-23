import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Algebra.Star.StarRingHom

/-!
# Complex conjugate inclusions of von Neumann algebras

The complex conjugate of a complex star-algebra has the same ring and adjoint, and a scalar `c`
acts on it as `conj c` does on the algebra. An inclusion is a complex conjugate of another one when
an isomorphism of this kind carries the smaller algebra onto the smaller one. The algebras may act
on different Hilbert spaces.

## Main definition

* `Subfactor.IsComplexConjugateVia N M P Q θ`: the map `θ` makes `P ⊆ Q` a complex conjugate of
  `N ⊆ M`.
-/

open scoped ComplexConjugate

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The inclusion `P ⊆ Q` is a complex conjugate of the inclusion `N ⊆ M` by means of `θ`: the map
`θ` is a ring isomorphism of `M` onto `Q` that keeps adjoints, is conjugate-linear over `ℂ`, and
maps `N` onto `P`.

See more: jones-morrison-snyder-index-5 p.19
Convention: the conjugate algebra, with the ring and the adjoint of `M` and with `c` acting as `conj c`, is taken up to isomorphism; no clause on the topology is needed, isomorphisms of von Neumann algebras that keep adjoints being isometric. -/
def IsComplexConjugateVia (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K)
    (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra) : Prop :=
  N ≤ M ∧ P ≤ Q ∧ (∀ x, θ (star x) = star (θ x)) ∧
    (∀ (c : ℂ) x, θ (c • x) = conj c • θ x) ∧
    ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N

end Subfactor
