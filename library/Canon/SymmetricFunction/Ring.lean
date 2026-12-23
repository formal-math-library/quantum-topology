/-
The ring of symmetric functions as the limit of the rings of symmetric polynomials.
-/
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Complete
import Mathlib.Algebra.DirectSum.Internal

/-!
# The ring of symmetric functions

Setting the last variable to zero takes the symmetric polynomials in `N + 1` variables to those in
`N` variables.  The ring of symmetric functions is the limit of these graded rings for `N → ∞`.

## Main definitions

* `SymmetricFunctionRing R`: the ring `Λ_R` of symmetric functions over `R`.
* `SymmetricFunctionRing.proj N`: the projection `π_N` to the polynomials in `N` variables.
* `SymmetricFunctionRing.ofComplete R`: the symmetric function that a polynomial in the complete
  functions `h₁, h₂, …` stands for.
-/

noncomputable section

open MvPolynomial FurtherTheory.SymmetricLimit

universe u

namespace SymmetricFunctionRing

/-- The symmetric functions of degree `k`, the limit for `N → ∞` of the symmetric polynomials of
degree `k` in `N` variables: such a function is a family `f` of homogeneous symmetric polynomials
`f N` in `N` variables, where `f (N + 1)` becomes `f N` when its last variable is set to zero. -/
def degreePart (R : Type u) [CommRing R] (k : ℕ) :
    Submodule R (∀ N : ℕ, MvPolynomial (Fin N) R) where
  carrier := {f | ∀ N, (f N).IsSymmetric ∧ (f N).IsHomogeneous k ∧
    killCompl (Fin.castSucc_injective N) (f (N + 1)) = f N}
  add_mem' := fun hf hg N => ⟨(hf N).1.add (hg N).1, (hf N).2.1.add (hg N).2.1, by
    simp [(hf N).2.2, (hg N).2.2]⟩
  zero_mem' := fun N => ⟨IsSymmetric.zero, isHomogeneous_zero _ _ k, map_zero _⟩
  smul_mem' := fun r f hf N => ⟨(hf N).1.smul r, (homogeneousSubmodule _ R k).smul_mem r (hf N).2.1,
    by simp [(hf N).2.2]⟩

/-- The degree of a product of symmetric functions is the sum of the degrees. -/
instance gradedMonoid (R : Type u) [CommRing R] : SetLike.GradedMonoid (degreePart R) where
  one_mem := fun _ => ⟨IsSymmetric.one, isHomogeneous_one _ _, map_one _⟩
  mul_mem := fun _ _ _ _ hf hg N => ⟨(hf N).1.mul (hg N).1, (hf N).2.1.mul (hg N).2.1, by
    simp [(hf N).2.2, (hg N).2.2]⟩

end SymmetricFunctionRing

/-- The graded ring `Λ_R` of symmetric functions over `R`, the limit for `N → ∞` of the graded
rings of symmetric polynomials in `N` variables: the finite sums of symmetric functions of one
degree, as a subalgebra of the families of polynomials in `N` variables for all `N`.

See more: morton-samuelson-homflypt-skein-algebra p.28
See more: lukac-idempotents-hecke-algebra p.2
See more: standard textbooks
Convention: the limit is that of graded rings, so that a symmetric function has finitely many degrees; the coefficients lie in any commutative ring R. -/
def SymmetricFunctionRing (R : Type u) [CommRing R] :
    Subalgebra R (∀ N : ℕ, MvPolynomial (Fin N) R) :=
  (DirectSum.coeAlgHom (SymmetricFunctionRing.degreePart R)).range

namespace SymmetricFunctionRing

variable {R : Type u} [CommRing R]

/-- The projection `π_N` of a symmetric function to the polynomials in `N` variables. -/
def proj (N : ℕ) : SymmetricFunctionRing R →ₐ[R] MvPolynomial (Fin N) R :=
  (Pi.evalAlgHom R (fun N : ℕ => MvPolynomial (Fin N) R) N).comp (SymmetricFunctionRing R).val

/-- A family of one degree is a symmetric function. -/
theorem mem_of_mem_degreePart {k : ℕ} {f : ∀ N : ℕ, MvPolynomial (Fin N) R}
    (hf : f ∈ degreePart R k) : f ∈ SymmetricFunctionRing R :=
  ⟨DirectSum.of (fun k => degreePart R k) k ⟨f, hf⟩, DirectSum.coeAlgHom_of (degreePart R) k _⟩

variable (R)

/-- The complete homogeneous symmetric function `h_k`: in any number of variables it is the sum of
all monomials of degree `k`. -/
def complete (k : ℕ) : SymmetricFunctionRing R :=
  ⟨fun N => hsymm (Fin N) R k, mem_of_mem_degreePart (k := k) fun N => by
    simp [hsymm_isSymmetric, isHomogeneous_hsymm, killCompl_hsymm]⟩

/-- The symmetric function that a polynomial in the complete homogeneous functions `h₁, h₂, …`
stands for, the variable with index `m` being `h_(m+1)`.

See more: morton-samuelson-homflypt-skein-algebra p.24
See more: standard textbooks -/
def ofComplete : MvPolynomial ℕ R →ₐ[R] SymmetricFunctionRing R :=
  aeval fun m => complete R (m + 1)

end SymmetricFunctionRing

end
