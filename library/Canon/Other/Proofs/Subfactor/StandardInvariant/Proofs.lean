import Canon.Other.Proofs.Subfactor.Hyperfinite
import Canon.Other.Proofs.Subfactor.StandardInvariant
import Canon.Other.Proofs.Lemmas.Subfactor.FiniteDepth
import Canon.Other.Proofs.Lemmas.Subfactor.GraphSequence
import Canon.Other.Proofs.Lemmas.Subfactor.LatticeRowData
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Assembly
import Canon.Other.Proofs.Lemmas.Subfactor.RowFiniteDimensional
import Canon.Other.Proofs.Lemmas.Subfactor.StandardInvariantTransport
import Canon.Other.Proofs.Lemmas.Subfactor.TowerExistence
import Canon.Other.Proofs.Lemmas.Subfactor.TowerRowData
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUniqueness

/-!
# The norm of the principal graph against the index, and the classification by standard invariants
-/

open scoped ENNReal ComplexOrder

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

namespace JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

theorem graphNorm_principalGraph_sq_le :
    T.principalGraph.graphNorm ^ 2 ≤ N.index := by
  have := T.finiteDimensional_evenRow
  refine (T.isRowData_evenRow.graphNorm_sq_le (T.isMinimalProjection_one 0)).trans_eq ?_
  rw [inv_inv, ENNReal.ofReal_toReal T.hasFiniteIndex]

end JonesTower

open scoped Classical in
/-- The squared norm of the principal graph is at most the index, with equality in finite depth;
for a finite graph the norm is the largest eigenvalue.
Route: the source quotes the result; a tower exists by iterating the basic construction
(`nonempty_jonesTower`). The trace of a vertex at level `k`, times `τ^(-k/2)`, is a
positive vector multiplied by `τ^(-1/2)` by the adjacency matrix, as the corner of `e` reflects
the diagram (`trace_eq_sum_neighbours`, `exists_eigenvector`); the Schur test gives the bound, and
equality if the graph is finite (`graphNorm_sq_le`, `graphNorm_sq_eq`). Push-down and Markov
property hold in every tower (`isRowData_evenRow`), and finite depth does not depend on the tower
(`finite_vertices_of_finite`); the largest eigenvalue is
`exists_graphNorm_eq_isGreatest`. -/
theorem graphNorm_principalGraph_sq_proved :
    (∀ (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
        (N : Subfactor M), N.HasFiniteIndex → Nonempty N.JonesTower ∧ ∀ T : N.JonesTower,
      T.principalGraph.graphNorm ^ 2 ≤ N.index ∧
        (N.HasFiniteDepth →
          Finite T.principalGraph.V ∧ T.principalGraph.graphNorm ^ 2 = N.index ∧
            N.IsAmenable)) ∧
    (∀ L : StandardLambdaLattice,
      L.principalGraph.graphNorm ^ 2 ≤ ENNReal.ofReal L.lam⁻¹ ∧
        (L.HasFiniteDepth →
          L.principalGraph.graphNorm ^ 2 = ENNReal.ofReal L.lam⁻¹ ∧ L.IsAmenable)) ∧
    ∀ (G : PointedGraph.{v}) [Fintype G.V],
      ∃ r : ℝ, G.graphNorm = ENNReal.ofReal r ∧
        IsGreatest {μ : ℝ | ∃ f : G.V → ℝ, f ≠ 0 ∧
          ∀ x, ∑ y, (G.mult x y : ℝ) * f y = μ * f x} r := by
  refine ⟨fun M _ _ _ N hN => ⟨nonempty_jonesTower N hN,
      fun T => ⟨T.graphNorm_principalGraph_sq_le, fun hd => ?_⟩⟩, fun L => ?_,
    fun G _ => G.exists_graphNorm_eq_isGreatest⟩
  · obtain ⟨T', hT'⟩ := hd.2
    have := T'.finite_vertices_of_finite T
    exact ⟨this, T.graphNorm_principalGraph_sq_eq, hd.1, T, T.graphNorm_principalGraph_sq_eq⟩
  · have : ∀ k, FiniteDimensional ℂ (L.row 0 k) := fun k => L.finiteDimensional 0 (0 + k)
    refine ⟨L.isRowData_row.graphNorm_sq_le (L.isMinimalProjection_one 0), fun hd => ?_⟩
    have : Finite (Subfactor.principalPart (L.rowProj 0) (L.rowIncl 0)
        (L.isMinimalProjection_one 0)).V := hd
    exact ⟨L.isRowData_row.graphNorm_sq_eq (L.isMinimalProjection_one 0),
      L.isRowData_row.graphNorm_sq_eq (L.isMinimalProjection_one 0)⟩

/-- Strongly amenable hyperfinite subfactors are conjugate exactly when their standard invariants
are isomorphic.
Route: Popa's theorem, which the sources quote. Conjugacy transports a tower
(`AreConjugate.exists_common_isStandardInvariant`). Conversely, as in Popa, a tunnel is made
generating: Følner sets of the principal graph (`JonesTower.exists_folnerLevel`), local
quantisation (`IsAmenableTunnel.exists_quantization`), local approximation on a small projection
(`IsAmenableTunnel.exists_piece`) and exhaustion (`IsAmenableTunnel.exists_unitary_approx`);
ergodicity packs the projections (`IsTunnel.exists_packing`). Departures: as both factors are
hyperfinite by hypothesis, matrix algebras of the tunnel give the almost invariant spaces
(`IsAmenableTunnel.exists_module`), with no hypertrace, and index one is uniqueness of the
hyperfinite factor (`exists_starAlgEquiv_of_isHyperfinite`). -/
theorem areConjugate_iff_standardInvariant_isIsomorphic_proved {M : Type u} [CStarAlgebra M]
    [FiniteVonNeumannAlgebra M] [IIOneFactor M] {Q : Type v} [CStarAlgebra Q]
    [FiniteVonNeumannAlgebra Q] [IIOneFactor Q] (N : Subfactor M) (P : Subfactor Q)
    (hM : IsHyperfinite M) (_hN : IsHyperfinite N) (hQ : IsHyperfinite Q) (_hP : IsHyperfinite P)
    (_hNf : N.HasFiniteIndex) (_hPf : P.HasFiniteIndex) (hNs : N.IsStronglyAmenable)
    (hPs : P.IsStronglyAmenable) :
    N.AreConjugate P ↔
      ∃ L L' : StandardLambdaLattice,
        N.IsStandardInvariant L ∧ P.IsStandardInvariant L' ∧ L.IsIsomorphic L' := by
  refine ⟨fun h => ?_, fun ⟨L, L', hL, hL', hiso⟩ =>
    areConjugate_of_isIsomorphic hM hQ hNs hPs hL hL' hiso⟩
  obtain ⟨-, -, hf, T, hT, -⟩ := hNs
  exact h.exists_common_isStandardInvariant ⟨hf, T, hT⟩

end Canon.Subfactor
