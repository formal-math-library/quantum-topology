import Canon.Other.Proofs.Manifold.SurfaceClass
import Canon.Other.Proofs.Manifold.Surface

/-!
# The Thurston norm of a closed 3-manifold

The complexity `χ₋` of a closed oriented surface and, as a relation, the least complexity of a
surface representing a given second homology class.
-/

noncomputable section

namespace Canon

/-- The compact orientable surface `S` has Thurston complexity `c`: for a list of its components,
of types `(gᵢ, bᵢ)`, the number `c` is the sum of `max 0 (-χ) = max 0 (2 gᵢ + bᵢ - 2)`.


-/
def HasThurstonComplexity {M : Type*} [TopologicalSpace M] (S : Set M) (c : ℤ) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Set M) (g b : Fin k → ℕ),
    IsComponentFamily S C ∧ (∀ i, IsSurfaceOfType (g i) (b i) (C i)) ∧
      c = ∑ i, max 0 (-surfaceEulerChar (g i) (b i))

variable {M : Type} [TopologicalSpace M]

/-- The class `α ∈ H₂(M; ℤ)` of the closed orientable 3-manifold `M` has Thurston norm `n`: some
closed oriented surface representing `α` has complexity `n` and none has less.


-/
def HasThurstonNorm (α : singularHomology 2 M) (n : ℤ) : Prop :=
  IsClosedTopologicalManifold 3 M ∧ IsOrientableManifold 3 M ∧
    IsLeast {c | ∃ S : Set M, IsRepresentedBySurface S α ∧ HasThurstonComplexity S c} n

/-- The closed surface `S` minimises complexity in its homology class `α ∈ H₂(M; ℤ)`, `M` a closed
orientable 3-manifold: it represents `α`, and its complexity is the norm of `α`, so no closed
surface representing `α` has less. This is a property of a surface, not a number.


-/
def IsThurstonNormMinimizing (S : Set M) (α : singularHomology 2 M) : Prop :=
  IsRepresentedBySurface S α ∧
    ∃ n : ℤ, HasThurstonNorm α n ∧ HasThurstonComplexity S n

end Canon

end
