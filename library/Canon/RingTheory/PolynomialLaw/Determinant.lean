import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.PolynomialLaw.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Defs.Basic

universe u

open scoped TensorProduct Polynomial

namespace PolynomialLaw

variable {A : Type u} [CommSemiring A]

/-- An `A`-polynomial law `f : R →ₚₗ[A] B` between `A`-algebras is *multiplicative* if each of
its components is multiplicative: `f_S (x * y) = f_S x * f_S y` for every commutative
`A`-algebra `S` and all `x y : S ⊗[A] R`. The unit condition `f_S 1 = 1` is not part of this
notion; the zero law is multiplicative.

See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Remark V.1.9.
Catalogue: nt-def-polynomial-law. -/
def IsMultiplicative {R B : Type*} [Semiring R] [Algebra A R] [Semiring B] [Algebra A B]
    (f : R →ₚₗ[A] B) : Prop :=
  ∀ (S : Type u) [CommSemiring S] [Algebra A S] (x y : S ⊗[A] R),
    f.toFun' S (x * y) = f.toFun' S x * f.toFun' S y

/-- An `A`-polynomial law `f : M →ₚₗ[A] N` is *homogeneous of degree `d`* if
`f_S (s • m) = s ^ d • f_S m` for every commutative `A`-algebra `S`, every `s : S` and every
`m : S ⊗[A] M`. The degree is a natural number; the zero law is homogeneous of every degree.

See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Remark V.1.9.
Catalogue: nt-def-polynomial-law. -/
def IsHomogeneous {M N : Type*} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
    (f : M →ₚₗ[A] N) (d : ℕ) : Prop :=
  ∀ (S : Type u) [CommSemiring S] [Algebra A S] (s : S) (m : S ⊗[A] M),
    f.toFun' S (s • m) = s ^ d • f.toFun' S m

/-- A *`d`-dimensional determinant* on an `A`-algebra `R` with values in `A` (Chenevier): an
`A`-polynomial law `D : R →ₚₗ[A] A` which is multiplicative, sends `1` to `1`, and is homogeneous
of degree `d`. A determinant of a group `G` with values in `A` is the case `R = A[G]`,
`MonoidAlgebra A G`. The `0`-dimensional determinant is the constant law `1`; the zero law is
never a determinant over a nonzero ring.

See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition V.1.8.
Catalogue: nt-def-determinant-in-the-sense-of-chenevier-lafforgue. -/
structure IsDeterminant {R : Type*} [Semiring R] [Algebra A R] (D : R →ₚₗ[A] A) (d : ℕ) :
    Prop where
  /-- `D_S (x * y) = D_S x * D_S y`. -/
  isMultiplicative : D.IsMultiplicative
  /-- `D_S 1 = 1`. -/
  map_one : ∀ (S : Type u) [CommSemiring S] [Algebra A S], D.toFun' S 1 = 1
  /-- `D_S (s • x) = s ^ d • D_S x`. -/
  isHomogeneous : D.IsHomogeneous d

end PolynomialLaw

namespace PolynomialLaw

variable {A : Type u} [CommRing A]

/-- The *characteristic polynomial* `D(1 - X r) ∈ A[X]` of an element `r` of an `A`-algebra `R`
under an `A`-polynomial law `D : R →ₚₗ[A] A`: the value of `D` on the `A`-algebra `A[X]` at
`1 - X ⊗ r`, read in `A[X]` through `A[X] ⊗[A] A ≃ A[X]`. For a determinant of a group `G` and
`g : G`, `D.charpoly (MonoidAlgebra.of A G g)` is the characteristic polynomial of `g`; it has
constant term `1` (the reversed convention, not `det(X - g)`).

See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition V.1.8.
Catalogue: nt-def-determinant-in-the-sense-of-chenevier-lafforgue. -/
noncomputable def charpoly {R : Type*} [Ring R] [Algebra A R] (D : R →ₚₗ[A] A) (r : R) : A[X] :=
  TensorProduct.rid A A[X] (D.toFun' A[X] (1 - (Polynomial.X : A[X]) ⊗ₜ[A] r))

/-- An `A`-polynomial law `D : A[G] →ₚₗ[A] A` on the group algebra of a topological group `G`
over a topological ring `A` is *continuous* if `G → A[X]`, `g ↦ D(1 - X g)`, is continuous, where
`A[X]` carries the coefficientwise (product) topology: every coefficient `g ↦ D(1 - X g)_i` is
a continuous map `G → A`. A continuous `d`-dimensional determinant is a determinant with this
property.

See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition V.1.8.
Catalogue: nt-def-determinant-in-the-sense-of-chenevier-lafforgue. -/
def IsContinuousCharpoly [TopologicalSpace A] {G : Type*} [Group G] [TopologicalSpace G]
    (D : MonoidAlgebra A G →ₚₗ[A] A) : Prop :=
  ∀ i : ℕ, Continuous fun g : G ↦ (D.charpoly (MonoidAlgebra.of A G g)).coeff i

end PolynomialLaw
