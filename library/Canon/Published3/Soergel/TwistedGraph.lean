/-
Soergel's bimodules of the regular functions on unions of twisted graphs.
-/
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Regular functions on unions of twisted graphs

Soergel's bimodules `R(A)`. Let `R` be the ring of the polynomial functions on a vector space `V`
on which a group `W` acts. For a set `A` of elements of `W` the regular functions on the union
`Gr(A)` of the twisted graphs `Gr(x) = {(x v, v)}`, `x ∈ A`, form a quotient of `R ⊗ R`, and so a
bimodule over `R`.

* `Published3.TwistedGraph.pullback`: the action of the linear maps on the ring of polynomials.
* `Published3.TwistedGraph.IsReflection`: the reflections among these actions.
* `Published3.TwistedGraph.restrict`: the restriction of functions to `Gr(A)`.
* `Published3.TwistedGraph.Functions`: the bimodule `R(A)`.
* `Published3.TwistedGraph.gradedPart`: the homogeneous parts of `R(A)`.
-/

open TensorProduct

noncomputable section

namespace Published3.TwistedGraph

section Reflection

variable {k : Type*} [Field k] {n : ℕ}

/-- The action `r ↦ r ∘ y` of a linear map `y` from `kⁿ` to itself on the ring of the polynomial
functions on `kⁿ`: the coordinate function `X j` goes to the linear form `v ↦ (y v) j`.

See more: soergel-2007-kl-polynomials-bimodules p.7
Convention: `pullback y r` is the `r ^ y` of the source, where `y` is in a group acting on the space; here it is any linear map. -/
def pullback (y : Module.End k (Fin n → k)) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.bind₁ (LinearMap.toMatrix' y).toMvPolynomial

/-- An endomorphism of the ring of the polynomial functions on `kⁿ` is a reflection when it is the
action of a linear reflection `s` of `kⁿ`: the space is the direct sum of a line of eigenvectors
of `s` with eigenvalue `-1` and the hyperplane of the vectors that `s` fixes.

See more: soergel-2007-kl-polynomials-bimodules p.3
See more: soergel-2007-kl-polynomials-bimodules p.8
Convention: the characteristic of `k` is not two in the source; in characteristic two there is no reflection in this sense. -/
def IsReflection (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) : Prop :=
  ∃ s : Module.End k (Fin n → k), Module.finrank k (s.eigenspace (-1)) = 1 ∧
    IsCompl (s.eigenspace (-1)) (s.eigenspace 1) ∧ σ = pullback s

end Reflection

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The restriction of functions on `V × V` to the union `Gr(A)` of twisted graphs, recorded on
each graph. Here `R` is the ring of the functions on `V`, an endomorphism `x` of `R` stands for
the action of a group element on functions, `(x g)(v) = g (x⁻¹ v)`, and the function `f ⊗ g` on
`V × V`, with the value `f(u) g(v)` at `(u, v)`, restricts to `f * x g` on the graph
`Gr(x) = {(x v, v)}`, a copy of `V` by the first coordinate.

See more: soergel-2007-kl-polynomials-bimodules p.7 -/
def restrict (A : Set (R →ₐ[k] R)) : R ⊗[k] R →ₐ[k] A → R :=
  AlgHom.pi fun x => Algebra.TensorProduct.productMap (AlgHom.id k R) x

/-- Soergel's bimodule `R(A)`: the regular functions on the union `Gr(A)` of the twisted graphs
of the elements of `A`, as the quotient of `R ⊗ R`, the functions on `V × V`, by the functions
that vanish on `Gr(A)`. The ring `R` acts from the left through the first factor of `R ⊗ R` and
from the right through the second.

See more: soergel-2007-kl-polynomials-bimodules p.7
Convention: `A` is any set of endomorphisms of any commutative algebra `R`, in the source the action of finitely many elements of a group on the polynomial functions on a representation over an infinite field; its grading is given by the subgroups `gradedPart`. -/
def Functions (A : Set (R →ₐ[k] R)) : Type _ :=
  R ⊗[k] R ⧸ RingHom.ker (restrict A)

instance (A : Set (R →ₐ[k] R)) : CommRing (Functions A) :=
  Ideal.Quotient.commRing _

/-- The functions on `V × V` act on the functions on `Gr(A)`; this is the bimodule structure. -/
instance (A : Set (R →ₐ[k] R)) : Algebra (R ⊗[k] R) (Functions A) :=
  Ideal.Quotient.algebra _

/-- The part of degree `n` of the bimodule `R(A)`, for a grading of `R` with the parts `𝒜 i`: the
restrictions to `Gr(A)` of the sums of functions `f ⊗ g` on `V × V` with `f` in `𝒜 i`, `g` in `𝒜 j`
and `i + j = n`. These parts make `R(A)` a graded bimodule if the elements of `A` keep the degrees.

See more: soergel-2007-kl-polynomials-bimodules p.7
Convention: any grading of `R` is allowed; the source has the grading by the integers with the linear functions on `V` in degree two. -/
def gradedPart {ι : Type*} [Add ι] (𝒜 : ι → Submodule k R) (A : Set (R →ₐ[k] R)) (n : ι) :
    AddSubgroup (Functions A) :=
  AddSubgroup.closure {x | ∃ i j, i + j = n ∧ ∃ f ∈ 𝒜 i, ∃ g ∈ 𝒜 j,
    algebraMap (R ⊗[k] R) (Functions A) (f ⊗ₜ g) = x}

end Published3.TwistedGraph
