import Canon.Other.Proofs.Subfactor.L2
import Canon.Other.Proofs.Subfactor.Basic

/-!
# Extremal subfactors

A subfactor `N ⊂ M` is extremal when the normalised traces of `M` and of the commutant of `N` on
`L²(M)` agree on the relative commutant `N′ ∩ M`.

## Main definitions

* `Canon.Subfactor.IsExtremal N`
-/

open scoped ComplexOrder

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- The commutant of a subfactor acting by left multiplication on `L²(M)`.
-/
noncomputable def commutantL2 (N : Subfactor M) : StarSubalgebra ℂ (L2 M →L[ℂ] L2 M) :=
  StarSubalgebra.centralizer ℂ (leftMul '' (N : Set M))

theorem leftMul_mem_commutantL2 {N : Subfactor M} {x : M} (hx : x ∈ N.relativeCommutant) :
    leftMul x ∈ N.commutantL2 := by
  rw [relativeCommutant, StarSubalgebra.mem_centralizer_iff] at hx
  rw [commutantL2, StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨a, ha, rfl⟩
  rw [← map_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact ⟨congrArg leftMul (hx a ha).1, congrArg leftMul (hx a ha).2⟩

/-- A subfactor is extremal if the commutant of `N` on `L²(M)` has a normalised, positive, tracial
functional that agrees with the trace of `M` on `N′ ∩ M`.

-/
def IsExtremal (N : Subfactor M) : Prop :=
  ∃ τ : N.commutantL2 →ₗ[ℂ] ℂ, τ 1 = 1 ∧ (∀ a b, τ (a * b) = τ (b * a)) ∧
    (∀ a, 0 ≤ τ (star a * a)) ∧
    ∀ (x : M) (hx : x ∈ N.relativeCommutant), τ ⟨leftMul x, leftMul_mem_commutantL2 hx⟩ = tr x

end Canon.Subfactor
