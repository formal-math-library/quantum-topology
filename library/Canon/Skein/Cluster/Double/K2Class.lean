import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The K₂-class of a feed A-torus

A feed `(I, ε, d)` consists of a finite set `I`, an integer matrix `ε` and positive integers
`d_i` such that `ε̃_ij = d_i ε_ij` is skew-symmetric. The coordinates `A_i` of the torus
`(G_m)^I` over `ℚ` are elements of the multiplicative group of the field of rational functions
`ℚ(A_i : i ∈ I)`, and the feed gives the element `∑ ε̃_ij · (A_i ∧ A_j)`, summed over the
unordered pairs of distinct indices, of the exterior square of that group.

## Main definitions

* `ClusterAlgebra.torusCoordinate i`: the coordinate `A_i` in the multiplicative group of the
  field of rational functions, written additively.
* `ClusterAlgebra.feedK2Term ε d i j`: the term `ε̃_ij · (A_i ∧ A_j)`.
* `ClusterAlgebra.feedK2Class ε d skew`: the element `W = ∑ ε̃_ij · (A_i ∧ A_j)`.
-/

noncomputable section

namespace ClusterAlgebra

variable {I : Type*}

/-- The coordinate `A_i` of the torus `(G_m)^I` over `ℚ` as an element of the multiplicative
group of its field of rational functions `ℚ(A_j : j ∈ I)`, the field of fractions of the
polynomials in the `A_j`; the group is written additively. -/
def torusCoordinate (i : I) : Additive (FractionRing (MvPolynomial I ℚ))ˣ :=
  Additive.ofMul (Units.mk0 (algebraMap (MvPolynomial I ℚ) _ (MvPolynomial.X i))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)))

/-- The term `ε̃_ij · (A_i ∧ A_j)` of the pair `(i, j)`, with `ε̃_ij = d_i ε_ij`, in the exterior
square of the multiplicative group of the field of rational functions. -/
def feedK2Term (ε : Matrix I I ℤ) (d : I → ℤ) (i j : I) :
    ⋀[ℤ]^2 (Additive (FractionRing (MvPolynomial I ℚ))ˣ) :=
  (d i * ε i j) • exteriorPower.ιMulti ℤ 2 ![torusCoordinate i, torusCoordinate j]

/-- When `ε̃` is skew-symmetric the term of a pair is the same for both of its orderings. -/
theorem feedK2Term_comm {ε : Matrix I I ℤ} {d : I → ℤ}
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) (i j : I) :
    feedK2Term ε d i j = feedK2Term ε d j i := by
  have h : ![torusCoordinate j, torusCoordinate i] =
      ![torusCoordinate i, torusCoordinate j] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext k
    fin_cases k <;> rfl
  rw [feedK2Term, feedK2Term, skew i j, h,
    AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1), neg_smul, smul_neg, neg_neg]

variable [Fintype I] [DecidableEq I]

/-- The element `W = ∑ ε̃_ij · (A_i ∧ A_j)` of the exterior square `Λ² ℚ(A)ˣ` of the
multiplicative group of the field of rational functions of the torus `(G_m)^I` over `ℚ`, for a
feed `(I, ε, d)`: an integer matrix `ε` and integers `d_i` such that `ε̃_ij = d_i ε_ij` is
skew-symmetric. The sum runs over the unordered pairs `{i, j}` of distinct elements of `I`; the
term of a pair is the same for both of its orderings, since `ε̃_ji · (A_j ∧ A_i)` equals
`ε̃_ij · (A_i ∧ A_j)`. The exterior square is that of the group as a `ℤ`-module, the quotient of
the tensor square by the elements `a ⊗ a`. Positivity of the `d_i` is not used.

See more: fock-goncharov-quantum-dilogarithm p.22 -/
def feedK2Class (ε : Matrix I I ℤ) (d : I → ℤ) (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    ⋀[ℤ]^2 (Additive (FractionRing (MvPolynomial I ℚ))ˣ) :=
  ∑ s ∈ Finset.univ.filter (fun s : Sym2 I => ¬ s.IsDiag),
    Sym2.lift ⟨feedK2Term ε d, feedK2Term_comm skew⟩ s

end ClusterAlgebra
