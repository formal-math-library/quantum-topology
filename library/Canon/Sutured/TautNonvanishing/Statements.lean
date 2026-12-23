/-
Statement: sutured Floer homology over the field with two elements detects tautness.
-/
import Canon.Sutured.Floer

/-!
# Taut sutured manifolds have non-zero homology

* `Sutured.homologyModTwo_nontrivial_of_isTaut`: over the field with two elements the homology of
  a taut balanced sutured manifold is non-zero, and that of an irreducible one that is not taut is
  zero.
-/

open scoped Manifold ContDiff

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Every balanced sutured manifold `(M, γ)` has an admissible balanced diagram, with non-empty
surface if `M` is not empty, every such diagram has data for nearly symmetric structures, and for
all these choices and a generic path the homology over the field with two elements is non-zero if `(M, γ)` is taut, and is zero if `M`
is irreducible and `(M, γ)` is not taut.

Convention: SFH over F₂ is read as the homology modulo two of every admissible diagram, data and generic path, the same up to isomorphism by invariance; the empty manifold, whose diagram has empty surface and so no data, is asked to have a diagram only.

Catalogue: qt-thm-w-step-taut-sutured-manifolds-have-nonzero-homology -/
theorem homologyModTwo_nontrivial_of_isTaut (γ : SuturedManifold o) (hγ : γ.IsBalanced) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface)) ∧
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) ∧
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        (γ.IsTaut → T.HoldsForGenericPath fun J => Nontrivial (D.homologyModTwo T J)) ∧
        (Manifold3.IsIrreducible M → ¬ γ.IsTaut →
          T.HoldsForGenericPath fun J => Subsingleton (D.homologyModTwo T J)) :=
  sorry

end Sutured
