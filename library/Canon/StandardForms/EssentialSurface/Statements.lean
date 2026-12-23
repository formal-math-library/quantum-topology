/-
Essential surfaces in irreducible 3-manifolds from positive-dimensional character varieties.
-/
import Canon.AlgebraicSet.Zariski
import Canon.CharacterVariety.Character
import Canon.Manifold.Orientation
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Submanifold
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Essential surfaces from a positive-dimensional character variety

For an irreducible 3-manifold whose boundary components inject on fundamental groups and are
not spheres, a component of positive dimension of the character variety gives a surface free of
spheres and discs, with all components π₁-injective and none parallel into the boundary.
-/

open scoped Manifold ContDiff

namespace StandardForms.EssentialSurface

/-- **Theorem of Culler and Shalen for an irreducible manifold.**  Let `M` be a compact,
connected, orientable, irreducible 3-manifold, with base point `x₀`, each component of whose
boundary is π₁-injective in `M` and is not a 2-sphere; the boundary may be empty.  If some
irreducible component of the `SL₂(ℂ)`-character variety of `π₁(M, x₀)` has dimension at least
`1`, then `M` has a nonempty compact properly embedded two-sided surface `S` such that every
component of `S` is π₁-injective in `M`, is neither a 2-sphere nor a disc, and is not parallel
into the boundary of `M`.

Convention: manifolds are smooth (no loss by Moise); spheres and discs are not counted as incompressible surfaces, which is why irreducibility and a π₁-injective boundary are assumed: otherwise S² × S¹ and the solid torus are counterexamples.

Catalogue: qt-thm-w-std-essential-surface-in-an-irreducible-manifold -/
theorem exists_essential_surface_of_one_le_dim_characterVariety {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hinj : ∀ p ∈ (𝓡∂ 3).boundary M,
      Manifold3.IsPi1Injective (connectedComponentIn ((𝓡∂ 3).boundary M) p))
    (hsph : ∀ p ∈ (𝓡∂ 3).boundary M,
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
        ¬ Manifold3.IsBoundaryParallel (connectedComponentIn S s) := sorry

end StandardForms.EssentialSurface
