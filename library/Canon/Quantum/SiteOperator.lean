import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The support of an operator on a system of sites

A quantum system on a finite set `X` of sites, with a finite set `L x` of basis states at the
site `x`, has the Hilbert space `EuclideanSpace ℂ (∀ x, L x)`: the tensor product of the local
spaces `ℂ ^ L x`, with the product states of basis vectors as its orthonormal basis. The local
dimension may change from site to site. The operators that act only on the tensor factors in a
set `S` of sites are those of the form `A ⊗ Id`: an operator `A` on the tensor factors in `S`,
tensored with the identity on all the others. The support of an operator is the smallest set of
sites on which it acts in this sense.

## Main definitions

* `Quantum.localOpOn`: the operator `A ⊗ Id`.
* `Quantum.support`: the support of an operator.
-/

namespace Quantum

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The operator `A ⊗ Id` on a system with sites `X` and basis states `L x` at the site `x`, for
a finite set `S` of sites and a matrix `A` indexed by the configurations on `S`: it acts by `A`
on the tensor factors in `S` and as the identity on the others. Its matrix entry at the
configurations `(x, y)` is the entry of `A` at the restrictions of `x` and `y` to `S` when `x`
and `y` agree outside `S`, and `0` otherwise. The operators of this form are the operators that
act only on the tensor factors in `S`. -/
noncomputable def localOpOn (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun x y : ∀ x, L x =>
      if ∀ i, i ∉ S → x i = y i then A (fun i => x i) (fun i => y i) else 0)

/-- The support of an operator `O` on a system with sites `X` and basis states `L x` at the site
`x`: the set of the sites that belong to every set `S` of sites for which `O` is of the form
`A ⊗ Id`, with an operator `A` on the tensor factors in `S` and the identity on the others. It is
the smallest such set: the operator acts only on the tensor factors in its support, and it is
of the form `A ⊗ Id` for a set `S` of sites exactly when `S` contains its support. A multiple of
the identity has empty support.

See more: rowell-wang-math-tqc p.30
Convention: an operator is supported on a set S of sites when it is A ⊗ Id for an operator A on the tensor factors in S; its support is the smallest such set. -/
def support (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) : Set X :=
  {x | ∀ S : Finset X, (∃ A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ, O = localOpOn S A) → x ∈ S}

end Quantum
