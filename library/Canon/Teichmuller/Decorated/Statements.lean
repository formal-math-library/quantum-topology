/-
Penner's lambda lengths as coordinates, and their Ptolemy relation.
-/
import Canon.Surface.IdealTriangulation.Moves
import Canon.Surface.Punctured
import Canon.Teichmuller.Decorated
import Canon.Teichmuller.LambdaLength

/-!
# Lambda lengths

The lambda lengths of the arcs of an ideal triangulation are coordinates on the decorated
Teichmüller space, and change by Ptolemy's relation under a flip.

## Main statements

* `Teichmuller.DecoratedSpace.exists_homeomorph_lambdaLength`: Penner's coordinates.
* `Teichmuller.DecoratedSpace.lambdaLength_ptolemy`: the Ptolemy relation.
-/

open Topology

namespace Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E : Type*}

/-- **Penner's lambda-length coordinates.**  Let `S` be a closed surface of genus `g` with `n ≥ 1`
punctures, `2g - 2 + n > 0`, and `T` an ideal triangulation.  There are finitely many arcs `e`.
At a decorated metric the arc `e` has exactly one signed length `δ e` between the horocycles,
which depends only on the point of decorated Teichmüller space; its lambda length in the
normalisation `exp (δ e / 2)` is the Penner coordinate `pennerCoordinate`.  Each of these is
real-analytic, and their family is a bijection of the decorated Teichmüller space onto the
positive orthant with continuous inverse, that is, a real-analytic homeomorphism.

Catalogue: qt-thm-w-penner-s-lambda-length-coordinates-on-decorated
Convention: the triangulation is given by ideal triangles glued to the surface, the same as a maximal family of disjoint non-isotopic essential arcs.
First proved or stated (we believe): Penner (1987), The decorated Teichmüller space of punctured surfaces; Penner (2003), Cell decomposition and compactification of Riemann's moduli space in decorated Teichmüller theory. -/
theorem exists_homeomorph_lambdaLength (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E) :
    Finite E ∧
      (∀ (x : DecoratedSpace ι) (e : E), HasSignedLength x (T.edgeSet e)
          (signedLength x (T.edgeSet e)) ∧
        ∀ δ, HasSignedLength x (T.edgeSet e) δ → δ = signedLength x (T.edgeSet e)) ∧
      (∀ e, IsRealAnalytic fun x : DecoratedSpace ι => pennerCoordinate x (T.edgeSet e)) ∧
      ∃ Φ : DecoratedSpace ι ≃ₜ (E → {r : ℝ // 0 < r}),
        ∀ x e, (Φ x e : ℝ) = pennerCoordinate x (T.edgeSet e) :=
  sorry

/-- **The Ptolemy relation.**  Let the arc `e` of the ideal triangulation `T` be the common side of
two different triangles with sides `a, b, e` and `c, d, e`, the sides `a, b, c, d` of the
quadrilateral in cyclic order.  The flip of `T` at `e` exists, and whenever `T'` is the flip, with
`f` its new arc and `λ = √2 exp (δ / 2)` the lambda length, every decorated metric has
`λ e * λ f = λ a * λ c + λ b * λ d`, all other arcs keeping their lambda lengths.

Catalogue: qt-thm-w-ptolemy-relation-for-penner-lambda-lengths-under
Convention: faces list their sides counterclockwise, so `a`, `b` follow `e` in the first and `c`, `d` in the second; the sides need not be distinct arcs; the new arc keeps the label of the old.
First proved or stated (we believe): Penner (1987), The decorated Teichmüller space of punctured surfaces. -/
theorem lambdaLength_ptolemy [DecidableEq F] (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hne : f₁ ≠ f₂) (he : T.side f₁ k₁ = T.side f₂ k₂) :
    (∃ T' : Surface.IdealTriangulation S F E, T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) ∧
      ∀ T' : Surface.IdealTriangulation S F E, T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ →
        ∀ x : DecoratedSpace ι,
          let lam : Set S → ℝ := lambdaLength x
          lam (T.edgeSet (T.side f₁ k₁)) * lam (T'.edgeSet (T.side f₁ k₁)) =
              lam (T.edgeSet (T.side f₁ (k₁ + 1))) * lam (T.edgeSet (T.side f₂ (k₂ + 1))) +
                lam (T.edgeSet (T.side f₁ (k₁ + 2))) * lam (T.edgeSet (T.side f₂ (k₂ + 2))) ∧
            ∀ e, e ≠ T.side f₁ k₁ → lam (T'.edgeSet e) = lam (T.edgeSet e) :=
  sorry

end Teichmuller.DecoratedSpace
