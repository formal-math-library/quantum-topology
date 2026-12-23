/-
Oriented manifolds as doubles of spaces.
-/
import Canon.Published2.Manifold.LocalDegree
import Canon.Published2.SpaceDouble

/-!
# Oriented doubles

The double of an oriented manifold `X` with boundary is the oriented manifold `X ∪ (-X)`: two copies
of `X` with opposite orientations.

## Main definitions

* `Published2.SpaceDouble.IsOriented o Φ`: the manifold oriented by `o` is the double `X ∪ (-X)`,
  through the homeomorphism `Φ`.
-/

open scoped Manifold

namespace Published2.SpaceDouble

variable {X : Type*} [TopologicalSpace X] {A : Set X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]

/-- The homeomorphism `Φ` makes the oriented manifold `N` the **double** `X ∪ (-X)` of the space `X`
along the subspace `A`: the two copies of `X` have opposite orientations.  That is, the map of `N`
that folds it onto the second copy reverses orientation at the points of the first copy off `A`.

See more: detcherry-kalfagianni-yang-tv-volume p.11
Convention: `X` has no orientation of its own, but off `A` that of the first copy; nothing is differentiable. -/
def IsOriented (o : Manifold.Orientation 𝓘(ℝ, E) N) (Φ : SpaceDouble A ≃ₜ N) : Prop :=
  ∀ x ∉ A, LocalDegree.PreservesOrientationAt o (-o) (fun y => Φ (inr A (fold A (Φ.symm y))))
    (Φ (inl A x))

end Published2.SpaceDouble
