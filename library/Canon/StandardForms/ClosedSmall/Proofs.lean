/-
Proof of the theorem on closed small manifolds and their skein algebra at `A = -1`.
-/
import Canon.StandardForms.ClosedSmall.Proofs.Finiteness
import Canon.StandardForms.ClosedSmall.Proofs.SolidTorus
import Canon.StandardForms.ClosedSmall.Statements

/-!
# Proof: closed small manifolds

The two halves are `StandardForms.ClosedSmall.finite_skeinModule_of_forall_surface` and the
lemmas of `Proofs/SolidTorus`.
-/

open scoped Manifold ContDiff

namespace StandardForms.ClosedSmall

universe u v

-- The statement is elaborated with this ring structure on `ℂ`; imports add another.
attribute [local instance high] NormedField.toNormedCommRing

/-- A closed irreducible orientable 3-manifold without closed two-sided π₁-injective surfaces of
positive genus has a finite-dimensional skein algebra at `A = -1`; a solid torus has an
infinite-dimensional one and no such surface.

Route: the splitting of Culler and Shalen along a curve of characters (2.2.1) is
`exists_surface_of_subvarietyDim`, whose surface is π₁-injective with components of positive genus
or spheres, the latter excluded by irreducibility; Theorem 10 of the source, from finitely many
characters to a finite-dimensional module, is
`Canon.SkeinModule.finite_neg_one_of_forall_subvarietyDim_lt`.  For the solid torus the module is
the character ring of the infinite cyclic group
(`Skein.exists_skeinModule_equiv_charRing_of_eq_one_or_eq_neg_one_proved`), a polynomial ring
(`CharacterVariety.CharRing.equivPolynomial`).  Departures: the power of the radical is replaced
by the isomorphism with the ring of invariants, as in `Manifold3.finite_skeinModule_of_isSmall_proved`;
two-sided surfaces are shown orientable, so that they have a genus. -/
theorem finite_skeinModule_closed_and_infinite_solidTorus_proved :
    (∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
        [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M),
        Manifold3.IsIrreducible M →
        (∀ (S : Set M) (g : ℕ), 1 ≤ g → Surface.IsOfType S g 0 0 → Manifold3.IsTwoSided S →
          ¬ Manifold3.IsPi1Injective S) →
        Module.Finite ℂ (Skein.SkeinModule o ℂ (-1))) ∧
      ∀ (V : Type v) [TopologicalSpace V] [T2Space V] [ChartedSpace (EuclideanHalfSpace 3) V]
        [IsManifold (𝓡∂ 3) ∞ V] [CompactSpace V] (o : Manifold.Orientation (𝓡∂ 3) V),
        Nonempty (V ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) →
        ¬ Module.Finite ℂ (Skein.SkeinModule o ℂ (-1)) ∧
          ∀ (S : Set V) (g : ℕ), 1 ≤ g → Surface.IsOfType S g 0 0 →
            ¬ Manifold3.IsPi1Injective S := by
  refine ⟨fun M _ _ _ _ _ _ _ o hirr hno => ?_, fun V _ _ _ _ _ o ⟨e⟩ =>
    ⟨not_finite_skeinModule_of_homeomorph_solidTorus o e, fun S g hg hS =>
      not_isPi1Injective_of_homeomorph_solidTorus e hg hS⟩⟩
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  exact finite_skeinModule_of_forall_surface o ModelWithCorners.Boundaryless.boundary_eq_empty hirr
    fun S _ _ _ h2 hinj g hg hS => hno S g hg hS h2 hinj

end StandardForms.ClosedSmall
