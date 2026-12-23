import Canon.Other.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Mathlib.Topology.Homotopy.Contractible

/-!
# Proof of Dehn's lemma
-/

namespace Canon

open Set Metric Topology

/-- Dehn's lemma for a disc which is nonsingular near its boundary, and for a null-homotopic
circle in the boundary.

Route: the sources quote the lemma (Papakyriakopoulos) without proof. For topological manifolds
it needs Moise's theorem, taken here in the form of a smooth structure near a compact set,
`Smoothing.exists_smoothNeighbourhood`; the loop theorem for a level surface is
`exists_smooth_levelDisc`. Departures: there is no triangulation; form (a) is
`DehnLemma.exists_isEmbedding_of_nonsingular_annulus`, which pushes the disc off a solid torus
about the annulus, and form (b) is reduced to it by a collar in
`DehnLemma.exists_isEmbedding_of_nullhomotopic_boundary`. -/
theorem dehn_lemma_disc_nonsingular_near_boundary_proved {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) :
    (∀ (f : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)) (r : ℝ), 0 < r → r < 1 →
      ∀ A : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        A = {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖} →
        InjOn f A → f ⁻¹' (f '' A) = A →
        (∃ h : A × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
          ∀ a : A, h (a, ⟨0, by norm_num⟩) = f a) →
        ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsEmbedding g ∧
          ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 → g x = f x) ∧
    ∀ γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, M), IsEmbedding γ →
      range γ ⊆ manifoldBoundary 3 M → γ.Nullhomotopic →
      ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsEmbedding g ∧
        g '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1} = range γ :=
  ⟨fun f _ hr hr1 _ hA hinj hpre htame ↦
    DehnLemma.exists_isEmbedding_of_nonsingular_annulus Smoothing.handleStraightens hM f hr hr1
      hA hinj hpre htame,
    fun γ hγ hγb hnull ↦
    DehnLemma.exists_isEmbedding_of_nullhomotopic_boundary
      Smoothing.handleStraightens hM γ hγ hγb hnull⟩

end Canon
