/-
Surface decomposition of sutured Floer homology over the field with two elements.
-/
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.FloerModTwo
import Mathlib.Algebra.DirectSum.Module

/-!
# Surface decomposition modulo two

* `Sutured.nonempty_homologyModTwo_equiv_directSum_outer`: along a nice surface the homology
  modulo two of the decomposed manifold is the sum of the outer summands of the original one.
-/

open scoped Manifold ContDiff DirectSum

namespace Sutured

/-- Juhász's surface decomposition theorem over the field with two elements: let a balanced
sutured manifold `(M, γ)` be decomposed along a nice surface `S` into a balanced `(M', γ')`.
Both have admissible balanced diagrams, with non-empty surface if the manifold is not empty, which
then carry data for nearly symmetric structures; and for any such diagrams and data and generic
paths of almost complex structures `SFH(M', γ')` is isomorphic to the sum of `SFH(M, γ, s)` over
the structures `s` that are outer for `S`.

Convention: SFH over F₂ is read as the homology modulo two of every admissible diagram, data and generic path; the empty manifold, whose diagram has empty surface and so no data, is asked to have a diagram only.

Catalogue: qt-thm-w-step-surface-decomposition-over-two-elements -/
theorem nonempty_homologyModTwo_equiv_directSum_outer {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M}
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
    [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'}
    (γ : SuturedManifold o) (γ' : SuturedManifold o') (S : DecomposingSurface γ)
    (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced) (hS : S.IsNice) (h : S.IsDecomposition γ') :
    (∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface)) ∧
    (∃ D' : BalancedDiagram γ', D'.IsAdmissible ∧ (Nonempty M' → Nonempty D'.Surface)) ∧
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] (D' : BalancedDiagram γ')
      [Nonempty D'.Surface], D.IsAdmissible → D'.IsAdmissible →
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) ∧
      Nonempty (SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)) ∧
      ∀ (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
        (T' : SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)),
        T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
          Nonempty (D'.homologyModTwo T' J' ≃ₗ[ZMod 2]
            ⨁ s : {s : γ.Spinc // S.IsOuter s}, D.spincHomologyModTwo T J s.1) :=
  sorry

end Sutured
