import Canon.Other.Proofs.Manifold.Torsion.SmoothEulerStructure

/-!
# Smooth nonsingular vector fields

A smooth nowhere-vanishing vector field. On an oriented three-manifold it determines a spin^c
structure, and the operations of gauge theory differentiate it.

## Main definitions

* `Canon.SmoothNonsingularField`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- A smooth vector field without zeros on a manifold without boundary.


-/
@[ext]
structure SmoothNonsingularField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] extends
    NonsingularVectorField n M where
  /-- It is smooth. -/
  contMDiff_toFun :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, toFun x⟩ : TangentBundle (𝓡 n) M)

namespace SmoothNonsingularField

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

instance : CoeFun (SmoothNonsingularField n M) fun _ => ∀ x : M, TangentSpace (𝓡 n) x :=
  ⟨fun u => u.toFun⟩

end SmoothNonsingularField

end Canon
