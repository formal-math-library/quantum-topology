/-
The conjecture of Gunningham, Jordan and Safronov on skein modules and Floer cohomology.
-/
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology.FramedSheaf
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedSheaf
import Canon.Skein.Module
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The conjecture of Gunningham, Jordan and Safronov

## Main definitions

* `FarTopology.SkeinFloer.SatisfiesGJSConjecture oM`: the degree zero rank is the dimension of
  the skein module over `ℚ(A)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.SkeinFloer

universe u

/-- The oriented three-manifold `(M, oM)` satisfies the conjecture of Gunningham, Jordan and
Safronov: the degree zero part of `HP_#(M)` with complex coefficients is finite dimensional and
its dimension is that of the Kauffman bracket skein module of `M` over `ℚ(A)`.  The conjecture is
that every closed connected oriented three-manifold has this property.  It fails for the surgery of
slope four on the figure-eight knot, an example in Gunningham, Jordan and Safronov, arXiv
1908.05233v5, Example 4.11 (`FurtherProofs.SkeinFloer.exists_not_satisfiesGJSConjecture`).

See more: detcherry-kalfagianni-sikora-small-manifolds p.40
Convention: a property of one manifold, which the conjecture asserts of every closed connected one; `HP_#` is read as the framed theory over the representation scheme, with complex coefficients; as it does not depend on the orientation, `oM` enters only the skein module. -/
def SatisfiesGJSConjecture {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∃ N : ℕ, HasFramedFloerRank ℂ M 0 N ∧
    Module.rank (RatFunc ℚ)
        (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
      (N : Cardinal)

end FarTopology.SkeinFloer

end
