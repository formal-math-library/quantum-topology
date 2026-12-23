import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Computes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram

/-!
# The code diagram of an oriented triangulation

An oriented triangulation of a connected closed oriented three-manifold gives a diagram of the
manifold whose code has one lower circle for each triangle, one upper circle for each edge and the
crossings of the state sum.

## Main results

* `Kuperberg.exists_codeDiagram`.
-/

noncomputable section

open Set Function

namespace Canon.Kuperberg

open TriangulationDiagram

/-- An oriented triangulation gives a diagram of the manifold whose crossings are the sides of
the triangles: the lower circle of a triangle passes its sides in turn, the upper circle of an
edge follows the triangles round it, and the genus is one more than the number of edges less that
of vertices. -/
theorem exists_codeDiagram {n : ℕ} {T : OrientedSingularManifold (Fin n)}
    {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier)
    (hf : T.IsOrientedTriangulation f M.orientation) :
    ∃ (g m m' r : ℕ) (c : CrossingCode m m' r) (point : Fin r ≃ T.Simplex 2 × Fin 3)
      (edgeNo : Fin m ≃ T.Simplex 1) (triNo : Fin m' ≃ T.Simplex 2),
      Nonempty (CodeDiagram M c g) ∧
      (∀ i p, p ∈ c.upper i ↔ triangleSide (point p) = edgeNo i) ∧
      (∀ i, ∀ p ∈ c.upper i, IsWireStep T (point p) (point ((c.upper i).formPerm p))) ∧
      (∀ j, c.lower j =
        [point.symm (triNo j, 0), point.symm (triNo j, 2), point.symm (triNo j, 1)]) ∧
      (∀ p, c.isPositive p = decide ((point p).2 ≠ 1)) ∧
      g + Fintype.card (T.Simplex 0) = m + 1 := by
  obtain ⟨F, hF, g, m, m', r, A, B, point, edgeNo, triNo, upper, lower, s, tA, tB, a, b, σ, τ, ι,
    U, V, hA, hB, hAB, hcode, hmem, hstep, hlower, hsign, ha, hb, hg, hι, hU, hV, hUV, hran,
    hPU, hPV, hDU, hDV, ho⟩ := exists_triangulationDiagram f hf
  exact ⟨g, m, m', r, ⟨upper, lower, s⟩, point, edgeNo, triNo,
    ⟨{  surface := F
        connectedSpace := hF
        lowerCurve := A
        upperCurve := B
        pairwise_disjoint_lower := hA
        pairwise_disjoint_upper := hB
        isTransverse := hAB
        lowerTime := tA
        upperTime := tB
        isCrossingCode := hcode
        lowerSystem := a
        upperSystem := b
        lowerIndex := τ
        upperIndex := σ
        lowerCurve_lowerIndex := ha
        upperCurve_upperIndex := hb
        incl := ι
        low := U
        high := V
        isEmbedding_incl := hι
        isClosed_low := hU
        isClosed_high := hV
        union_eq_univ := hUV
        range_incl := hran
        cuttingMap_low := hPU
        cuttingMap_high := hPV
        boundsDiscSystem_low := hDU
        boundsDiscSystem_high := hDV
        areOrientedHomeomorphic := ho }⟩,
    hmem, hstep, hlower, hsign, hg⟩

end Canon.Kuperberg

end
