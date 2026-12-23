/-
The map of Roger and Yang from the skein algebra is the projection to the algebra of curves.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Projection
import Canon.Skein.RogerYang.ClassicalLimit.Proofs.Curves

/-!
# The map to the classical limit is the projection of links

The classical limit of a punctured surface is the algebra of curves
(`FurtherTheory.RogerYang.exists_algEquiv_curveAlgebra_of_isPuncturedSurface`).  After this
identification the map of Roger and Yang from the skein algebra sends every link to its projection.

## Main results

* `FurtherTheory.RogerYang.exists_algEquiv_projection_eq_curve`.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang

noncomputable section

universe u

namespace FurtherTheory.RogerYang

/-- **The map of Roger and Yang is the projection.**  After the identification of the classical
limit with the algebra of curves, the map from the skein algebra sends every link to its
projection. -/
theorem exists_algEquiv_projection_eq_curve {Sbar : Type u} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) {R R' : Type*} [CommRing R] [CommRing R'] (f : R' →+* R) {s : R'ˣ}
    {u' : ↥(range (Subtype.val : U → Sbar))ᶜ → R'ˣ} {u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ}
    (hs : f s = 1) (hu : ∀ v, f (u' v) = u v) :
    ∃ e : ClassicalLimit o R u ≃ₐ[R] CurveAlgebra o R u, ∀ L,
      e (ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L)) =
        CurveAlgebra.mk o R u L :=
  (exists_algEquiv_curveAlgebra_of_isPuncturedSurface o hU hn hgn u).imp fun _ he L => by
    rw [projection_mk, he]

end FurtherTheory.RogerYang
