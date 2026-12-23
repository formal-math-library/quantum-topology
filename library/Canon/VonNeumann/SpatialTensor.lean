/-
The spatial tensor product of two von Neumann algebras.
-/
import Canon.VonNeumann.Generated
import Canon.VonNeumann.HilbertTensor
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The spatial tensor product of von Neumann algebras

The Hilbert tensor product of `H` and `K` is the completion of their algebraic tensor product for
`⟪ξ ⊗ η, ξ' ⊗ η'⟫ = ⟪ξ, ξ'⟫ ⟪η, η'⟫`. For von Neumann algebras `M` on `H` and `N` on `K` the
operators `x ⊗ 1` and `1 ⊗ y` on it generate the spatial tensor product `M ⊗̄ N`.

## Main definitions

* `VonNeumannAlgebra.leftAmp`, `VonNeumannAlgebra.rightAmp`: `x ⊗ 1` and `1 ⊗ y`.
* `VonNeumannAlgebra.spatialTensor`: `M ⊗̄ N`.
-/

open scoped TensorProduct InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The operator `x ⊗ 1`. -/
def leftAmp (x : H →L[ℂ] H) : HilbertTensor H K →L[ℂ] HilbertTensor H K :=
  (x.rTensor K).completion

/-- The operator `1 ⊗ y`. -/
def rightAmp (y : K →L[ℂ] K) : HilbertTensor H K →L[ℂ] HilbertTensor H K :=
  (y.lTensor H).completion

@[simp] theorem leftAmp_tensorVector (x : H →L[ℂ] H) (ξ : H) (η : K) :
    leftAmp x (tensorVector ξ η) = tensorVector (x ξ) η :=
  ContinuousLinearMap.completion_apply_coe _ _

@[simp] theorem rightAmp_tensorVector (y : K →L[ℂ] K) (ξ : H) (η : K) :
    rightAmp y (tensorVector ξ η) = tensorVector ξ (y η) :=
  ContinuousLinearMap.completion_apply_coe _ _

variable [CompleteSpace H] [CompleteSpace K]

/-- The generators `x ⊗ 1` and `1 ⊗ y` of the spatial tensor product. -/
def tensorGenerators (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    Set (HilbertTensor H K →L[ℂ] HilbertTensor H K) :=
  leftAmp '' (M : Set (H →L[ℂ] H)) ∪ rightAmp '' (N : Set (K →L[ℂ] K))

/-- The spatial tensor product `M ⊗̄ N`: the von Neumann algebra on the Hilbert tensor product
that the operators `x ⊗ 1`, `x` in `M`, and `1 ⊗ y`, `y` in `N`, generate. It is given as the
double commutant of these operators and their adjoints.

See more: bdh-conformal-nets-iv p.7
See more: standard notion (Hiai, Concise lectures on selected topics of von Neumann algebras, arXiv:2004.02383,
Section 1.2; Anantharaman and Popa, An introduction to II1 factors) -/
def spatialTensor (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    VonNeumannAlgebra (HilbertTensor H K) :=
  generated (tensorGenerators M N)

theorem leftAmp_mem_spatialTensor {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {x : H →L[ℂ] H} (hx : x ∈ M) : leftAmp x ∈ spatialTensor M N :=
  subset_generated _ (Or.inl ⟨x, hx, rfl⟩)

theorem rightAmp_mem_spatialTensor {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {y : K →L[ℂ] K} (hy : y ∈ N) : rightAmp y ∈ spatialTensor M N :=
  subset_generated _ (Or.inr ⟨y, hy, rfl⟩)

/-- `x ⊗ 1` as an element of `M ⊗̄ N`. -/
def leftFactor {M : VonNeumannAlgebra H} (N : VonNeumannAlgebra K)
    (x : M.toStarSubalgebra) : (spatialTensor M N).toStarSubalgebra :=
  ⟨leftAmp x.1, leftAmp_mem_spatialTensor x.2⟩

/-- `1 ⊗ y` as an element of `M ⊗̄ N`. -/
def rightFactor (M : VonNeumannAlgebra H) {N : VonNeumannAlgebra K}
    (y : N.toStarSubalgebra) : (spatialTensor M N).toStarSubalgebra :=
  ⟨rightAmp y.1, rightAmp_mem_spatialTensor y.2⟩

end VonNeumannAlgebra
