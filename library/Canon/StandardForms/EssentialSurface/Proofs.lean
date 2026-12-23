import Canon.StandardForms.EssentialSurface.Statements
import Canon.StandardForms.EssentialSurface.Proofs.ReducedSurface

/-!
# Proof of the theorem of Culler and Shalen for an irreducible manifold

The statement `exists_essential_surface_of_one_le_dim_characterVariety` follows from the reduced
surface of an ideal point, by irreducibility for the sphere components and by the π₁-injectivity
of the boundary for the disc components.
-/

open scoped Manifold ContDiff

namespace StandardForms.EssentialSurface

-- `ℂ` gets its normed ring structure from its normed field, as in the statement.
attribute [local instance high] NormedField.toNormedCommRing

/-- A component of positive dimension of the character variety of a compact, connected,
orientable, irreducible 3-manifold with π₁-injective boundary components other than spheres gives
a compact two-sided surface with π₁-injective components, none a sphere, a disc or parallel into
the boundary.

Route: the ideal point and its action without fixed vertex, for which Przytycki and Sikora cite
Culler and Shalen, are `Canon.CharacterVariety.exists_idealPoint_isNontrivialAction`; the reduced
Stallings surface is `Canon.BassSerreTree.exists_reduced_surface`. A sphere component would bound
a ball by irreducibility; a disc component is excluded by `isEmpty_homeomorph_closedBall`, whose
rim bounds a disc in the boundary by `Manifold3.IsPi1Injective.exists_extension` and is then
excluded by `Canon.IsSmoothTwoSidedSurface.not_boundsDiscIn_boundary`. Departures: the surface is
a smooth level set; connectedness, orientability and the exclusion of boundary spheres are not
used. -/
theorem exists_essential_surface_of_one_le_dim_characterVariety_proved {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (_hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hinj : ∀ p ∈ (𝓡∂ 3).boundary M,
      Manifold3.IsPi1Injective (connectedComponentIn ((𝓡∂ 3).boundary M) p))
    (_hsph : ∀ p ∈ (𝓡∂ 3).boundary M,
      ¬ Nonempty (connectedComponentIn ((𝓡∂ 3).boundary M) p ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (x₀ : M)
    (h : ∃ Z ∈ AlgebraicSet.irreducibleComponents
        (CharacterVariety.characterCoordinateRing (FundamentalGroup M x₀)),
      1 ≤ AlgebraicSet.dim (CharacterVariety.characterCoordinateRing (FundamentalGroup M x₀)) Z) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
      Manifold3.IsTwoSided S ∧
      ∀ s ∈ S, Manifold3.IsPi1Injective (connectedComponentIn S s) ∧
        ¬ Nonempty (connectedComponentIn S s ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ Nonempty (connectedComponentIn S s ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
        ¬ Manifold3.IsBoundaryParallel (connectedComponentIn S s) := by
  rw [← TopManifold.boundary_eq_modelBoundary] at hinj
  obtain ⟨S, hne, hc, hprop, h2, hS⟩ := exists_surface hirr x₀ hinj h
  exact ⟨S, hne, hc, hprop, h2, fun s hs =>
    let ⟨hpi, hball, hdisc, hpar⟩ := hS s hs
    ⟨hpi, fun ⟨e⟩ => hball.false e, fun ⟨e⟩ => hdisc.false e, hpar⟩⟩

end StandardForms.EssentialSurface
