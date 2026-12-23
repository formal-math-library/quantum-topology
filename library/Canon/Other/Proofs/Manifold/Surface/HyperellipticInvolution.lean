import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Hyperelliptic involutions

A hyperelliptic involution of a closed oriented surface of genus `g` is the mapping class of an
orientation preserving involution with exactly `2 * g + 2` fixed points.
-/

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- An orientation preserving self-diffeomorphism of a closed oriented surface of genus `g` is a
hyperelliptic involution when it squares to the identity and has exactly `2 * g + 2` fixed points.


-/
def IsHyperellipticDiffeomorphism (g : ℕ) {o : ManifoldOrientation I M}
    (φ : markedDiffeomorphismGroup o ∅) : Prop :=
  IsSurfaceOfType g 0 M ∧ φ * φ = 1 ∧
    (Function.fixedPoints (φ : M ≃ₜ M)).ncard = 2 * g + 2

namespace MappingClassGroup

/-- A mapping class of a closed oriented surface of genus `g` is a hyperelliptic involution when
it is the class of a hyperelliptic involution of the surface.


-/
def IsHyperellipticInvolution (g : ℕ) {o : ManifoldOrientation I M}
    (f : MappingClassGroup o ∅) : Prop :=
  ∃ φ : markedDiffeomorphismGroup o ∅,
    IsHyperellipticDiffeomorphism g φ ∧ MappingClassGroup.mk o ∅ φ = f

/-- A hyperelliptic involution squares to the trivial mapping class. -/
lemma IsHyperellipticInvolution.mul_self {g : ℕ} {o : ManifoldOrientation I M}
    {f : MappingClassGroup o ∅} (h : IsHyperellipticInvolution g f) : f * f = 1 := by
  obtain ⟨φ, ⟨-, hφ, -⟩, rfl⟩ := h
  rw [← map_mul, hφ, map_one]

end MappingClassGroup

end Canon
