import Canon.Lemmas.Links.CompactQuantumGroup.Coefficient
import Canon.Published.CompactQuantumGroup.CoefficientBasis

/-!
# The counit and the antipode of a compact quantum group

On the coefficient algebra of a compact quantum group the counit and the antipode are the linear
maps with `ε v_ij = δ_ij` and `S v_ij = v_ji*` for every finite-dimensional unitary corepresentation
`v`.

## Main definitions

* `Published.CompactQuantumGroup.counit hΔ`: the counit.
* `Published.CompactQuantumGroup.antipode hΔ`: the antipode.
-/

noncomputable section

open CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  (hΔ : IsCompactQuantumGroup Δ)

/-- The linear map on the coefficient algebra with the values `F v i j` on the coefficients `v_ij`
of chosen representatives `v` of the irreducible corepresentations. -/
def ofCoefficients {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (F : ∀ {m : ℕ} {v : Matrix (Fin m) (Fin m) A}, IsUnitaryCorepMatrix Δ v → Fin m → Fin m → M) :
    coefficientAlgebra hΔ →ₗ[ℂ] M :=
  have hu := (exists_isRepresentativeSystem Δ).choose_spec.choose_spec.choose_spec
  (coefficientBasis hΔ hu).constr ℂ fun p => F (hu.isUnitaryCorepMatrix p.1) p.2.1 p.2.2

/-- A linear map with the values `F` on all coefficients is given by those on representatives. -/
theorem ofCoefficients_eq {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {F : ∀ {m : ℕ} {v : Matrix (Fin m) (Fin m) A}, IsUnitaryCorepMatrix Δ v → Fin m → Fin m → M}
    {f : coefficientAlgebra hΔ →ₗ[ℂ] M} (h : ∀ {m : ℕ} {v : Matrix (Fin m) (Fin m) A}
      (hv : IsUnitaryCorepMatrix Δ v) (i j : Fin m), f (coefficient hΔ hv i j) = F hv i j) :
    ofCoefficients hΔ F = f :=
  Module.Basis.constr_eq _ _ fun p => by
    rw [coefficientBasis, Module.Basis.mk_apply, h]

/-- The *counit* of the coefficient algebra: the linear map with `ε v_ij = δ_ij` for every
finite-dimensional unitary corepresentation `v`.

See more: banica-principles-operator-algebras p.167
See more: bdv-ergodic-coactions-with p.6 -/
def counit : coefficientAlgebra hΔ →ₗ[ℂ] ℂ :=
  ofCoefficients hΔ fun _ i j => if i = j then 1 else 0

/-- The *antipode* of the coefficient algebra: the linear map with `S v_ij = v_ji*` for every
finite-dimensional unitary corepresentation `v`.

See more: banica-principles-operator-algebras p.167
See more: bdv-ergodic-coactions-with p.6 -/
def antipode : coefficientAlgebra hΔ →ₗ[ℂ] coefficientAlgebra hΔ :=
  ofCoefficients hΔ fun hv i j => star (coefficient hΔ hv j i)

/-- The counit is an algebra homomorphism. -/
theorem exists_algHom_eq_counit :
    ∃ ε : coefficientAlgebra hΔ →ₐ[ℂ] ℂ, ε.toLinearMap = counit hΔ := by
  obtain ⟨ε, _, h⟩ := exists_counit_antipode hΔ
  exact ⟨ε, (ofCoefficients_eq hΔ fun hv i j => (h _ _ hv i j).1).symm⟩

variable {m : ℕ} {v : Matrix (Fin m) (Fin m) A} (hv : IsUnitaryCorepMatrix Δ v) (i j : Fin m)

/-- The value of the counit on a coefficient of any unitary corepresentation. -/
theorem counit_coefficient : counit hΔ (coefficient hΔ hv i j) = if i = j then 1 else 0 := by
  obtain ⟨ε, _, h⟩ := exists_counit_antipode hΔ
  rw [counit, ofCoefficients_eq hΔ (f := ε.toLinearMap) fun hv i j => (h _ _ hv i j).1]
  exact (h m v hv i j).1

/-- The value of the antipode on a coefficient of any unitary corepresentation. -/
theorem antipode_coefficient :
    antipode hΔ (coefficient hΔ hv i j) = star (coefficient hΔ hv j i) := by
  obtain ⟨_, S, h⟩ := exists_counit_antipode hΔ
  rw [antipode, ofCoefficients_eq hΔ (f := S) fun hv i j => (h _ _ hv i j).2]
  exact (h m v hv i j).2

end Published.CompactQuantumGroup

end
