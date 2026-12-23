/-
Proof of the disc embedding theorem.
-/
import Canon.Lemmas.DiscEmbedding.Main.FramedBoundary
import Canon.Lemmas.DiscEmbedding.NormalThickening
import Canon.Lemmas.DiscEmbedding.Proofs.Main
import Canon.TopManifold.FlatDisc.Statements

/-!
# Proof of the disc embedding theorem

The discs are given normal thickenings, the theorem for thickened discs gives flat discs which
over the circles are these thickenings squeezed, and such discs have the framed boundaries of
the immersed ones.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold

-- the instances on `Set M` that the statement elaborates with
attribute [local instance 2000] ChainCompletePartialOrder.toPartialOrder
  HeytingAlgebra.toOrderBot

/-- Freedman's disc embedding theorem for a simply connected 4-manifold.

Route: general position, tubing and Whitney moves make the spheres geometrically dual
(`DiscEmbedding.exists_geometricDuals`, `DiscEmbedding.exists_dualTubeFamily`) and give first
stages with dual spheres in a simply connected complement (`DiscEmbedding.exists_firstStages`);
height raising is by rounds of storeys with null double loops (`DiscEmbedding.exists_round`),
iterated in ever smaller rooms (`DiscEmbedding.isNodeStep`) to models of towers
(`DiscEmbedding.PairedDiscs.exists_towerModels`); in the endgame the holes of the design shrink
(`DiscEmbedding.LevelTori.shrinksInNullFamilies_levelHole`) and the filled design gives a flat
handle (`DiscEmbedding.DesignFilling.exists_flatHandle`), whence the flat discs
(`DiscEmbedding.exists_flatDiscs_of_placedModels`).
Departures: the towers are trees of models in a standard handle, and framings are carried by
normal thickenings of the given discs. -/
theorem exists_flatDiscs_of_algebraicDualSpheres_proved {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [SimplyConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 4) M)
    {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin 2) → M)
    (g : Fin n → Manifold.FramedImmersedSphere M)
    (hf : ∀ i, Manifold.IsGenericDiscImmersion (f i))
    (hdisj : Pairwise fun i j =>
      Disjoint (f i '' Metric.sphere 0 1) (f j '' Metric.sphere 0 1))
    (hfg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
      (f i ∘ OpenPartialHomeomorph.univUnitBall) (if i = j then 1 else 0))
    (hgg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.sphereOrientation 2) (g i).core 0)
    (hμ : ∀ i, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o (g i).core = 0) :
    ∃ e : Fin n →
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → M,
      (∀ i, IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range fun x => e i (x, 0)) (range fun x => e j (x, 0))) ∧
      ∀ i, HasFramedBoundaryOf (e i) (f i) := by
  choose F hF using fun i => DiscEmbedding.exists_isNormalThickening (hf i)
  obtain ⟨e, he, hd, hs⟩ := DiscEmbedding.exists_flatDiscs_of_dualSpheres o f g hf hF hdisj hfg
    hgg hμ
  refine ⟨e, he, fun i j hij => (hd hij).mono
    (range_comp_subset_range (fun x => (x, (0 : EuclideanSpace ℝ (Fin 2)))) (e i))
    (range_comp_subset_range (fun x => (x, (0 : EuclideanSpace ℝ (Fin 2)))) (e j)),
    fun i => ?_⟩
  obtain ⟨c, hc, hce⟩ := hs i
  exact DiscEmbedding.hasFramedBoundaryOf_of_eq_squeeze (hf i).injOn_sphere (hF i) hc hce

end TopManifold
