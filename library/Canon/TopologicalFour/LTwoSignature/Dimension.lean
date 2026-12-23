/-
The regular representation of matrices over a group algebra and the von Neumann dimension.
-/
import Canon.Lemmas.VonNeumann.EllTwoReindex
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Matrices over a group algebra as operators, and the von Neumann dimension

For a group `Γ` the Hilbert space `ℓ²(Γ)ⁿ` is realised as the square-summable functions on
`Γ × Fin n`.  The group acts on it by left translations, and a matrix over `ℂ[Γ]` acts by
multiplication from the right, which commutes with the translations.  The von Neumann dimension of
a closed subspace invariant under the translations is the trace of its orthogonal projection.

## Main definitions

* `TopologicalFour.LTwo.translate g`: left translation of `ℓ²(Γ)ⁿ` by `g`.
* `TopologicalFour.LTwo.regularOperator A`: the operator of the matrix `A` over `ℂ[Γ]`.
* `TopologicalFour.LTwo.vonNeumannDimension V`: the dimension `dim_Γ V`.
-/

noncomputable section

namespace TopologicalFour.LTwo

open GroupVonNeumann

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- Left translation of `ℓ²(Γ)ⁿ` by a group element `g`, the same in each of the `n` summands: the
basis vector at `(h, i)` goes to the one at `(g * h, i)`.

See more: cot-knot-concordance-whitney p.31 -/
def translate (g : Γ) : GroupL2 (Γ × Fin n) ≃ₗᵢ[ℂ] GroupL2 (Γ × Fin n) :=
  lpReindex ((Equiv.mulLeft g).prodCongr (Equiv.refl (Fin n)))

/-- The operator of right multiplication by `h` from the summand `i` to the summand `j`: it sends
the basis vector at `(g, i)` to the one at `(g * h, j)` and kills the other summands. -/
def shift (h : Γ) (i j : Fin n) : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n) :=
  ((lpReindex ((Equiv.mulRight h).prodCongr (Equiv.swap i j))).toContinuousLinearEquiv :
      GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n)).comp
    (restrictProj {p : Γ × Fin n | p.2 = i})

/-- The bounded operator on `ℓ²(Γ)ⁿ` given by an `n × n` matrix `A` over the group algebra `ℂ[Γ]`:
a row of square-summable functions is multiplied by `A` from the right.  It commutes with the left
translations.

See more: cot-knot-concordance-whitney p.31
Convention: as multiplication is from the right, the operator of a product `A * B` is that of `A` followed by that of `B`; the basis vector at `(g, i)` goes to the sum of the `(A i j) h` times those at `(g * h, j)`. -/
def regularOperator (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) :
    GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n) :=
  ∑ i, ∑ j, (A i j).coeff.sum fun h c => c • shift h i j

/-- The **von Neumann dimension** `dim_Γ V` of a closed subspace `V` of `ℓ²(Γ)ⁿ` invariant under
the left translations: the trace of the orthogonal projection `P` onto `V`, that is the sum over
the `n` summands of `⟨P eᵢ, eᵢ⟩ = ‖P eᵢ‖²`, where `eᵢ` is the basis vector at the identity of
`Γ` in the summand `i`.

See more: cot-knot-concordance-whitney p.31
Convention: meant for invariant closed subspaces, the source's domain; the same formula is the value for any subspace with an orthogonal projection, and `Γ` may be any group, countable or not. -/
def vonNeumannDimension (V : Submodule ℂ (GroupL2 (Γ × Fin n))) [V.HasOrthogonalProjection] : ℝ :=
  ∑ i, ‖V.starProjection (delta ((1 : Γ), i))‖ ^ 2

end TopologicalFour.LTwo

end
