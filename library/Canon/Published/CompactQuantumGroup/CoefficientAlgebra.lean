import Canon.Lemmas.Links.CompactQuantumGroup.MatrixCoefficients

/-!
# The coefficient algebra of a compact quantum group

The coefficients of the finite-dimensional unitary corepresentations of a compact quantum group
`(A, Δ)` form a dense unital `*`-subalgebra `𝒜` of `A`.

## Main definitions

* `Published.CompactQuantumGroup.coefficientAlgebra hΔ`: the `*`-algebra `𝒜`.
* `Published.CompactQuantumGroup.coefficient hΔ hv i j`: the coefficient `v_ij` as an element
  of `𝒜`.
-/

noncomputable section

open CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- The *coefficient algebra* `𝒜` of a compact quantum group `(A, Δ)`: the unital `*`-subalgebra
of `A` that consists of the linear combinations of the coefficients of the irreducible
finite-dimensional unitary corepresentations.

See more: bdv-ergodic-coactions-with p.6 -/
def coefficientAlgebra (hΔ : IsCompactQuantumGroup Δ) : StarSubalgebra ℂ A where
  carrier := matrixCoefficients Δ
  mul_mem' ha hb := by
    obtain ⟨S, hS, -⟩ := exists_isHopfStarSubalgebra hΔ
    rw [← hS] at ha hb ⊢
    exact mul_mem ha hb
  add_mem' := (matrixCoefficients Δ).add_mem
  algebraMap_mem' c := by
    obtain ⟨S, hS, -⟩ := exists_isHopfStarSubalgebra hΔ
    rw [← hS]
    exact algebraMap_mem S c
  star_mem' ha := by
    obtain ⟨S, hS, -⟩ := exists_isHopfStarSubalgebra hΔ
    rw [← hS] at ha ⊢
    exact star_mem ha

variable (hΔ : IsCompactQuantumGroup Δ) {m : ℕ} {v : Matrix (Fin m) (Fin m) A}
  (hv : IsUnitaryCorepMatrix Δ v) (i j : Fin m)

include hv in
/-- The coefficient algebra holds the coefficients of every finite-dimensional unitary
corepresentation. -/
theorem apply_mem_coefficientAlgebra : v i j ∈ coefficientAlgebra hΔ :=
  apply_mem_matrixCoefficients hv i j

/-- The *matrix coefficient* `v_ij` of a finite-dimensional unitary corepresentation `v`, as an
element of the coefficient algebra.

See more: bdv-ergodic-coactions-with p.6 -/
def coefficient : coefficientAlgebra hΔ :=
  ⟨v i j, apply_mem_coefficientAlgebra hΔ hv i j⟩

end Published.CompactQuantumGroup

end
