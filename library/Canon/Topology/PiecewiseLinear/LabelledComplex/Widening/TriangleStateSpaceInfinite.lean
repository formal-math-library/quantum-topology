import Canon.Topology.PiecewiseLinear.LabelledComplex
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality

namespace LabelledComplexWidening.TriangleStateSpaceInfinite

/-- The positively oriented triangle `+T(1, 2, 12)` with `H(a, b, c) = ℕ →₀ ℚ` for all labels:
its state space `triangleStateSpace H 1 1 2 12` is `ℕ →₀ ℚ`, and that space `H(1, 2, 12)` is not a
finite-dimensional `ℚ`-space (a finite-dimensional space has no basis indexed by `ℕ`), so the
source's assumption that `H(a, b, c)` is finite-dimensional fails at this instance.
Catalogue: qt-def-state-space-of-a-labelled-triangle. -/
theorem triangleStateSpace_not_finite :
    triangleStateSpace (fun _ _ _ : ℕ => ModuleCat.of ℚ (ℕ →₀ ℚ)) 1 1 2 12 =
        ModuleCat.of ℚ (ℕ →₀ ℚ) ∧
      ¬ Module.Finite ℚ ((fun _ _ _ : ℕ => ModuleCat.of ℚ (ℕ →₀ ℚ)) 1 2 12) ∧
      ¬ Module.Finite ℚ
        (triangleStateSpace (fun _ _ _ : ℕ => ModuleCat.of ℚ (ℕ →₀ ℚ)) 1 1 2 12) := by
  have hH : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := fun _ =>
    (Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))).false
  exact ⟨if_pos rfl, hH, hH⟩

/-- The space `H(e₁₂, e₀₂, e₀₁)` of the standard triangle labelled `e_ij = 10 i + j`, with
`H(a, b, c) = ℕ →₀ ℚ` for all labels, is `ℕ →₀ ℚ`, not a finite-dimensional `ℚ`-space.
Catalogue: qt-def-state-space-of-a-labelled-triangle. -/
theorem triangleSpace_not_finite :
    SimplexLabelling.triangleSpace (fun _ _ _ : ℕ => ModuleCat.of ℚ (ℕ →₀ ℚ))
        (fun p : {p : Fin 3 × Fin 3 // p.1 < p.2} => 10 * p.1.1.val + p.1.2.val) =
        ModuleCat.of ℚ (ℕ →₀ ℚ) ∧
      ¬ Module.Finite ℚ (SimplexLabelling.triangleSpace
        (fun _ _ _ : ℕ => ModuleCat.of ℚ (ℕ →₀ ℚ))
        (fun p : {p : Fin 3 × Fin 3 // p.1 < p.2} => 10 * p.1.1.val + p.1.2.val)) := by
  have hH : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := fun _ =>
    (Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))).false
  exact ⟨rfl, hH⟩

/-- The printed case: with the finite-dimensional spaces `H(a, b, c) = ℚ^a`, the positively
oriented triangle `+T(12, 2, 1)` has a finite-dimensional state space.
Catalogue: qt-def-state-space-of-a-labelled-triangle. -/
theorem triangleStateSpace_finite_printed :
    Module.Finite ℚ
      (triangleStateSpace (fun a _ _ : ℕ => ModuleCat.of ℚ (Fin a → ℚ)) 1 12 2 1) := by
  rw [show triangleStateSpace (fun a _ _ : ℕ => ModuleCat.of ℚ (Fin a → ℚ)) 1 12 2 1 =
    ModuleCat.of ℚ (Fin 12 → ℚ) from if_pos rfl]
  exact inferInstanceAs (Module.Finite ℚ (Fin 12 → ℚ))

end LabelledComplexWidening.TriangleStateSpaceInfinite
