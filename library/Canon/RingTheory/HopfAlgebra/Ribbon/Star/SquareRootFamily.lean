import Canon.RingTheory.HopfAlgebra.Ribbon.Star
import Mathlib.Analysis.InnerProductSpace.TensorProduct

open TensorProduct

universe u v w x

namespace HopfAlgebra

variable {𝕜 : Type u} {H : Type v} [RCLike 𝕜] [Ring H] [HopfAlgebra 𝕜 H] {ι : Type w}
  {V : ι → Type x} [∀ I, NormedAddCommGroup (V I)] [∀ I, InnerProductSpace 𝕜 (V I)]
  [∀ I, FiniteDimensional 𝕜 (V I)]

/-- `κ = (κ_I)` is a set of square roots of the ribbon eigenvalues of the family `τ = (τ^I)`,
normalised by (3.13): `κ_I² = v^I` for every `I`, and there is a chosen basis `C^a[IJ|K]`,
`a = 1, …, N_K^{IJ}`, of each space of Clebsch–Gordan maps `V^I ⊗ V^J → V^K` with
`C^a[IJ|K] (τ^I ⊗ τ^J)(R') C^b[IJ|L]* = δ_{a,b} δ_{K,L} κ_I κ_J / κ_K`, where
`R' = Σ r² ⊗ r¹` is the flipped `R` and `C*` the adjoint. The factor `δ_{K,L}` is written as two
clauses: for `K = L` the composite is `δ_{a,b} κ_I κ_J / κ_K` times the identity of `V^K`; for
`K ≠ L` it is `0`. The maps `C^a` are a chosen basis of `clebschGordanSpace`, not every element
of it. `κ_K = 0` is not
excluded by the type; the print divides by `κ_K`, here the field's `x / 0 = 0`.
See more: alekseev-grosse-schomerus-i, eq. (3.13).
Catalogue: qt-con-ribbon-eigenvalues-v-i-and-their-square-roots-i. -/
def IsRibbonSquareRootFamily (R : H ⊗[𝕜] H) (v : H) (τ : ∀ I, H →ₐ[𝕜] Module.End 𝕜 (V I))
    (κ : ι → 𝕜) : Prop :=
  (∀ I, IsRibbonSquareRoot (τ I) v (κ I)) ∧
    ∃ C : ∀ I J K, Module.Basis (Fin (fusionRule (τ I) (τ J) (τ K))) 𝕜
        (clebschGordanSpace (τ I) (τ J) (τ K)),
      (∀ I J K (a b : Fin (fusionRule (τ I) (τ J) (τ K))),
        (C I J K a : V I ⊗[𝕜] V J →ₗ[𝕜] V K) ∘ₗ
            Module.endTensorEndAlgHom (R := 𝕜) (S := 𝕜) (A := 𝕜)
              (Algebra.TensorProduct.map (τ I) (τ J) (TensorProduct.comm 𝕜 H H R)) ∘ₗ
          LinearMap.adjoint (C I J K b : V I ⊗[𝕜] V J →ₗ[𝕜] V K) =
        if a = b then (κ I * κ J / κ K) • LinearMap.id else 0) ∧
      ∀ I J K L, K ≠ L → ∀ (a : Fin (fusionRule (τ I) (τ J) (τ K)))
        (b : Fin (fusionRule (τ I) (τ J) (τ L))),
        (C I J K a : V I ⊗[𝕜] V J →ₗ[𝕜] V K) ∘ₗ
            Module.endTensorEndAlgHom (R := 𝕜) (S := 𝕜) (A := 𝕜)
              (Algebra.TensorProduct.map (τ I) (τ J) (TensorProduct.comm 𝕜 H H R)) ∘ₗ
          LinearMap.adjoint (C I J L b : V I ⊗[𝕜] V J →ₗ[𝕜] V L) = 0

end HopfAlgebra
