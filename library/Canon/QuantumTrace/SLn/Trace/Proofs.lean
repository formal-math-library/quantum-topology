/-
Proof of the existence of Lê and Yu's SLn quantum trace.
-/
import Canon.QuantumTrace.SLn.Trace.Statements
import Canon.Lemmas.QuantumTrace.SLn.Existence
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Lemmas.Skein.SLnCounit.RowBalance
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem

/-!
# Existence of the `SLₙ` quantum trace: proof

The splitting homomorphisms come from the sweep theorem of cutting along an edge, and the trace
is assembled from them and the evaluation of the stated skein of the half-plane.
-/

open scoped Manifold ContDiff
open Skein Skein.SLnTriangle Skein.SLnCounit SLnSkein

universe u v t

namespace Skein

/-- **Existence of the Lê–Yu `SLₙ` quantum trace**, proof of
`Skein.exists_slnQuantumTrace`.

Route: Lê and Sikora's splitting theorem, which Lê and Yu cite, is
`Surface.IsEdgeGluing.existsUnique_isSLnSplittingHom`, proved here by a sweep of the cutting arc
through a collar.  As in the source the trace cuts the surface into triangles
(`SLnTriangle.exists_isSLnQuantumTrace`).  The map of the ideal triangle and its homogeneity in
the variables of each side, by which the triangles fit together, are
`SLnTriangle.exists_homogeneous_triangleMap`; its values on the arcs at the corners, the source's
explicit form, are `SLnTriangle.isSLnTriangleMap_of_triangleImage`.  Departure: the triangle map
does not come from a quantum torus frame of the reduced skein algebra of the triangle; it is built
from the functional on the stated skein of the half-plane that Lê and Sikora's isomorphism for the
monogon gives, obtained here from Reshetikhin–Turaev values of drawings
(`Skein.SLnCounit.exists_isEvaluation`). -/
theorem exists_slnQuantumTrace_proved {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] [IsDomain R]
    (w : Rˣ) :
    (∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), Surface.IsPuncturedBordered o →
      Surface.IsEdgeGluing o₀ o a b pr →
      ∃! θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ) ∧
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, hval⟩ := exists_isEvaluation (w ^ n) hn
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.existsUnique_isSLnSplittingHom hn (w ^ n), ?_⟩
  exact SLnTriangle.exists_isSLnQuantumTrace_of_isEvaluation hn w hε
    (fun _ _ _ hL hG _ hj => exists_signCount_eq_of_isValue (w ^ n) hval hL hG hj)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => (h.existsUnique_isSLnSplittingHom hn (w ^ n)).exists)

end Skein
