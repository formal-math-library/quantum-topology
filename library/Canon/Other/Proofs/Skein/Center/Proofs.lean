import Canon.Other.Proofs.Lemmas.Skein.Center.FiniteType
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Existence
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Mathlib.GroupTheory.OrderOfElement

/-!
# Proof of the theorem on the centre of the skein algebra at a root of unity
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The centre of the skein algebra of a surface of finite type at a root of unity.

Route: centrality by Theorem 3.8 of the source (`IsChebyshevThreading.map_evenSkeins_mem_center`,
`Skein.aeval_chebyshev_flatLift_mem_center`) and of peripheral loops
(`SkeinAlgebra.commute_skein_of_isPeripheral`); the sphere with at most two punctures as in the
source (`SkeinAlgebra.center_eq_adjoin_of_genus_zero`, which also takes three punctures); the
torus by the product to sum formula (`center_skeinAlgebra_of_genus_one`). Departure: in place of
lead terms on a triangulation (Proposition 3.11, Lemma 4.4) and of triangular diagrams in
Dehn–Thurston coordinates (Theorem 3.19), both punctured and closed surfaces take lead terms on a
band graph (`Skein.BandModel.exists_diagramData`) and a count of residues by loops with partners
meeting them once or twice (`SkeinAlgebra.center_eq_adjoin_of_surface`,
`IsPuncturedClosedSurface.exists_pantsSystem`); the cases are put together in
`SkeinAlgebra.center_eq_adjoin_of_isFiniteTypeSurface`. -/
theorem center_skeinAlgebra_eq_proved (F : Type*) [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (hF : IsFiniteTypeSurface (𝓡 2) F) (o : ManifoldOrientation (𝓡 2) F)
    (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    (∃ Ch : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o ℂ ζ,
        IsChebyshevFrobenius Ch) ∧
      ∀ Ch : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o ℂ ζ,
        IsChebyshevFrobenius Ch →
          (¬4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) =
            Algebra.adjoin ℂ (Set.range Ch ∪ peripheralSkeins o ℂ ζ)) ∧
          (4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) =
            Algebra.adjoin ℂ
              (Ch '' evenSkeins o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) ∪ peripheralSkeins o ℂ ζ)) := by
  have := hF.t2Space
  exact ⟨(SkeinAlgebra.exists_isChebyshevThreading o hζ).imp fun _ hCh => ⟨hζ, rfl, hCh⟩,
    fun _ hCh => SkeinAlgebra.center_eq_adjoin_of_isFiniteTypeSurface hF o hζ hCh.2.2⟩

end Canon

end
