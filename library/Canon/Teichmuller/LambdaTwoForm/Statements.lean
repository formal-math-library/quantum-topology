/-
The Weil–Petersson form as the exchange two-form of lambda lengths.
-/
import Canon.Cluster.FieldSeedMutationAt
import Canon.FurtherNotions.WeilPetersson.Form
import Canon.Surface.IdealTriangulation.Moves
import Canon.Surface.Punctured
import Canon.Teichmuller.LambdaLength
import Canon.Teichmuller.LambdaTwoForm
import Canon.Teichmuller.TwoFormPullback

/-!
# The Weil–Petersson form and the exchange matrix of an ideal triangulation

The Weil–Petersson form is the one that comes from the Petersson product of quadratic differentials.
In lengths and twists it is a multiple of `∑ dℓᵢ ∧ dτᵢ`: this is Wolpert's theorem, proved as
`FurtherNotions.WeilPetersson.isForm_weilPeterssonPullback`.

## Main statements

* `Teichmuller.exists_weilPeterssonPullback_eq_smul_lambdaTwoForm`: in lambda lengths the
  Weil–Petersson form is a universal multiple of the exchange two-form, which is therefore the
  same for all ideal triangulations of the oriented surface.
-/

universe u

open Topology

namespace Teichmuller

/-- **The Weil–Petersson form of a punctured-surface cluster algebra.**  There is one nonzero
number `k` such that for every closed surface with `n ≥ 1` punctures and `2g - 2 + n > 0`, oriented
by charts `o`, and every ideal triangulation `T` of it the following hold, with `λ e` the Penner
coordinate of the edge `e`.  The pullback of the Weil–Petersson form along the map `π` that forgets
the horocycles, written in the coordinates `λ`, is `k` times the form of the skew-adjacency matrix
of `T` in the logarithms of `λ`, and the forms of two triangulations are one form on decorated
Teichmüller space.  In particular a flip keeps the form, and when neither triangulation has a
self-folded triangle the flip is the mutation, at the edge that is flipped, of the seed that
consists of the variables `λ` and the matrix.

Catalogue: qt-thm-w-weilpetersson-form-of-a-punctured-surface-cluste
Convention: faces list their sides counterclockwise, that is, they are positive in the charts `o`; a change of coordinates is a `Φ` with `λ' = Φ ∘ λ`, pulling the form of `T'` back to that of `T`; the labels of the seed are any numbers `σ` of the edges, all exchangeable.
First proved or stated (we believe): Penner (1992), Weil–Petersson volumes; Gekhtman, Shapiro, Vainshtein (2005), Cluster algebras and Weil–Petersson forms. -/
theorem exists_weilPeterssonPullback_eq_smul_lambdaTwoForm :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ (S Sbar : Type u) [TopologicalSpace S] [TopologicalSpace Sbar]
      (ι : S → Sbar) (g n : ℕ), Surface.IsPuncturedSurface ι g n → 1 ≤ n → 2 < 2 * g + n →
      ∀ o : Set (OpenPartialHomeomorph S ℂ), FurtherTheory.IsOrientedAtlas o →
      ∀ (F E : Type) [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
        (T : Surface.IdealTriangulation S F E), o ⊆ FurtherTheory.positiveCharts T →
        let lam : DecoratedSpace ι → E → ℝ := fun x e =>
          DecoratedSpace.pennerCoordinate x (T.edgeSet e)
        (∃ π : (E → ℝ) → FiniteAreaSpace S, (∀ x : DecoratedSpace ι, π (lam x) = x.forget) ∧
          ∀ x : DecoratedSpace ι, FurtherNotions.WeilPetersson.IsForm o π (lam x)
            fun v w => k * lambdaTwoForm T (lam x) v w) ∧
        (∀ (F' E' : Type) [Fintype F'] [Fintype E'] [DecidableEq E']
          (T' : Surface.IdealTriangulation S F' E'), o ⊆ FurtherTheory.positiveCharts T' →
          let lam' : DecoratedSpace ι → E' → ℝ := fun x e =>
            DecoratedSpace.pennerCoordinate x (T'.edgeSet e)
          ∃ Φ : (E → ℝ) → E' → ℝ, (∀ x, Φ (lam x) = lam' x) ∧ ∀ x,
            DifferentiableAt ℝ Φ (lam x) ∧ ∀ v w,
              pullbackTwoForm Φ (lambdaTwoForm T') (lam x) v w = lambdaTwoForm T (lam x) v w) ∧
        ∀ (T' : Surface.IdealTriangulation S F E) (f₁ f₂ : F) (k₁ k₂ : Fin 3),
          f₁ ≠ f₂ → T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ →
          let lam' : DecoratedSpace ι → E → ℝ := fun x e =>
            DecoratedSpace.pennerCoordinate x (T'.edgeSet e)
          (∃ Φ : (E → ℝ) → E → ℝ, (∀ x, Φ (lam x) = lam' x) ∧ ∀ x,
            DifferentiableAt ℝ Φ (lam x) ∧ ∀ v w,
              pullbackTwoForm Φ (lambdaTwoForm T') (lam x) v w = lambdaTwoForm T (lam x) v w) ∧
          ((∀ f i, T.side f i ≠ T.side f (i + 1)) → (∀ f i, T'.side f i ≠ T'.side f (i + 1)) →
            ∀ (N : ℕ) (σ : Fin N ≃ E) (e₀ : (Finset.univ : Finset (Fin N))), σ e₀ = T.side f₁ k₁ →
              ∀ x, Cluster.SkewSymmetrizableSeed.mutationAt e₀ (lam x ∘ σ)
                  (T.skewAdjacency.submatrix σ (σ ∘ Subtype.val)) =
                (lam' x ∘ σ, T'.skewAdjacency.submatrix σ (σ ∘ Subtype.val))) :=
  sorry

end Teichmuller
