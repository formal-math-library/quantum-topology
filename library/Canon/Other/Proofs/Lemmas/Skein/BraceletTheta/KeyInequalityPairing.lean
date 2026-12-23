import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.KeyInequality
import Canon.Other.Proofs.Lemmas.Skein.SeedCompatibility
import Canon.Other.Proofs.QuantumGroup.Cluster.Scattering

/-!
# The key inequality in the seed of a triangulation

When all vertices are on the boundary, the degree pairing of the seed of a triangulation is four
times the sum over the interior edges. So a degree given by the negative places of a dominated
signing pairs nonpositively with the coordinates of the exponent of its colouring, and to zero
exactly when no segment changes its sign.

## Main results

* `Canon.TriangleGluing.seriesPairing_clusterExchangeMatrix`
* `Canon.TriangleGluing.IsDominatedSigning.seriesPairing_edgeCoordinate_nonpos`
* `Canon.TriangleGluing.IsDominatedSigning.seriesPairing_edgeCoordinate_eq_zero_iff`
-/

noncomputable section

open Finset Matrix

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} [Fintype E]

/-- The degree pairing of the seed of a triangulation is four times the sum over the interior
edges. -/
theorem seriesPairing_clusterExchangeMatrix [Finite F]
    (hG : ∀ c, ¬Relation.TransGen G.NextCorner c c) (n : G.interiorEdges →₀ ℕ) (x : E → ℤ) :
    QuantumSeed.seriesPairing G.clusterExchangeMatrix G.orientationMatrix n x =
      4 * ∑ j : G.interiorEdges, x j * n j := by
  classical
  rw [QuantumSeed.seriesPairing, QuantumSeed.seriesExponent, Matrix.mulVec_mulVec, dotProduct,
    mul_sum]
  simp only [Matrix.mulVec, dotProduct, G.orientationMatrix_mul_clusterExchangeMatrix hG, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (j : E) (fun i _ hij => by simp [hij]) fun h => absurd (mem_univ _) h,
    if_pos rfl]
  ring

namespace IsDominatedSigning

variable [Fintype F] {c : F × Fin 3 → ℕ} {M M' : F × Fin 3 → ℕ → Prop}
  (hM : G.IsDominatedSigning c M M') (hc : G.IsCornerData fun k => (c k : ℤ)) (k : E → ℕ)
include hM hc

open scoped Classical in
omit hc [Fintype F] in
/-- The sum over all edges is that over the interior ones, boundary edges having no negative
place. -/
theorem sum_mul_negative (hk : ∀ h, k (G.side h.1 h.2) =
      ((range (sideCount c h)).filter (M h)).card) (x : E → ℤ) :
    ∑ e, x e * k e = ∑ j : G.interiorEdges, x j * k j := by
  rw [sum_coe_sort G.interiorEdges (fun e => x e * (k e : ℤ))]
  refine (sum_subset (subset_univ _) fun e _ he => ?_).symm
  obtain ⟨h, rfl⟩ := G.exists_side_eq e
  have hb : G.IsBoundarySide h :=
    (G.ncard_incidences (G.side h.1 h.2)).resolve_right fun h2 => he <| by
      rw [interiorEdges]
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, IsInteriorEdge]
      exact h2
  rw [hk h, filter_eq_empty_iff.2 fun q hq => hM.boundary h hb q (mem_range.1 hq)]
  simp

open scoped Classical in
/-- **Key inequality, in the seed.** The degree of a signing pairs nonpositively with the
coordinates of its colouring. -/
theorem seriesPairing_edgeCoordinate_nonpos (hG : ∀ c, ¬Relation.TransGen G.NextCorner c c)
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card)
    (n : G.interiorEdges →₀ ℕ) (hn : ∀ j : G.interiorEdges, n j = k j) :
    QuantumSeed.seriesPairing G.clusterExchangeMatrix G.orientationMatrix n
      (G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ))) ≤ 0 := by
  have := hM.sum_edgeCoordinate_mul_negative_nonpos hc k hk
  rw [hM.sum_mul_negative k hk] at this
  rw [seriesPairing_clusterExchangeMatrix hG]
  simp only [hn]
  omega

open scoped Classical in
/-- **Equality, in the seed.** That pairing vanishes exactly when the negative places are the
dominating ones and no segment changes its sign. -/
theorem seriesPairing_edgeCoordinate_eq_zero_iff (hG : ∀ c, ¬Relation.TransGen G.NextCorner c c)
    (hk : ∀ h, k (G.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card)
    (n : G.interiorEdges →₀ ℕ) (hn : ∀ j : G.interiorEdges, n j = k j) :
    QuantumSeed.seriesPairing G.clusterExchangeMatrix G.orientationMatrix n
        (G.edgeCoordinate (G.edgeSum fun l => (c l : ℤ))) = 0 ↔
      (∀ h, ∀ q < sideCount c h, (M h q ↔ M' h q)) ∧
        ∀ l, ∀ j < c l, M' l j → M' (nextSide l) (sideCount c (nextSide l) - 1 - j) := by
  rw [← (hM.sum_edgeCoordinate_mul_negative_nonpos_and hc k hk).2, hM.sum_mul_negative k hk,
    seriesPairing_clusterExchangeMatrix hG]
  simp only [hn]
  omega

end IsDominatedSigning

end Canon.TriangleGluing
