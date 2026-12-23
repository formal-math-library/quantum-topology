/-
Every mapping class of a punctured surface has a representative on a fat graph.
-/
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking
import Canon.Lemmas.Surface.FatGraph.FlipChain
import Canon.Lemmas.Surface.FatGraph.LiftOrientation
import Canon.Surface.NielsenThurstonTypes.Proofs.Spine

/-!
# Representatives

A punctured surface of negative Euler characteristic has an ideal triangulation, and a
homeomorphism carries it to another one, joined to it by diagonal exchanges.  So every mapping
class is represented on the dual graph of the triangulation.

* `Surface.FatGraph.exists_represents`: every mapping class has a representative.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

/-- **Every mapping class of a punctured surface of negative Euler characteristic has a
representative** on a normal graph. -/
theorem exists_represents {S Sbar : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
    {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (hn : 0 < n) (hχ : 2 < 2 * g + n) (f : HomeoMod o (∅ : Set S)) :
    ∃ (G : FatGraph) (r : FatMap G G), G.IsNormal ∧ Represents r f := by
  have := hS.connectedSpace
  obtain ⟨N, J, A, hA⟩ := hS.exists_idealTriangulation_forall_not_isBoundaryEdge hn hχ
  obtain ⟨Γ, C, E, _, _, _, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_marking_of_connected A
  induction f using QuotientGroup.induction_on with
  | _ φ =>
    obtain ⟨Φ, hΦ⟩ := T.exists_orderNormalizer_congr φ.2.1
    obtain ⟨hπ', hL'⟩ := hΦ _ A π hπ hL
    obtain ⟨r, hr⟩ := exists_represents_of_realisations A hA φ hπ hL hπ' hL'
    exact ⟨_, r, isNormal_ofTriangulation, hr⟩

end FatGraph

end Surface

end
