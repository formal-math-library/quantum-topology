import Canon.Subfactor.ADE.Statements
import Canon.Lemmas.Graph.SmallNorm.Dynkin
import Canon.Subfactor.ADE.Proofs.Shapes

/-!
# Principal graphs of subfactors of index four: proof

The principal graph of a subfactor of index `4` is connected, locally finite and without loops,
`‖Γ‖² ≤ 4`, with equality if it is finite; by Smith's theorem it is an extended or an infinite
Dynkin diagram.
-/

open scoped ENNReal

namespace Subfactor

open PointedGraph

universe u v

/-- **Popa's principal graphs in index 4.**

Route: existence of the principal graph is
`Subfactor.exists_isPrincipalGraph_of_jonesIndex_ne_top`; connectedness is
`Subfactor.IsPrincipalGraph.connected`; `‖Γ‖² ≤ [M : N]`, with equality at finite depth, is
`Subfactor.sq_graphNorm_le_jonesIndex_of_isPrincipalGraph`; Smith's classification of the
connected graphs of norm at most `2` is `SmallNormGraph.classify_of_graphNorm_le`, and the
finite Dynkin diagrams have norm less than `2` (`SmallNormGraph.Finite.graphNorm_lt`); the
translation to the diagrams is `SmallNormGraph.Extended.underlyingIsomorphic` and
`SmallNormGraph.Infinite.underlyingIsomorphic`. Departure: only the list of possible shapes is
proved, as the statement asks, and hyperfiniteness is not used. -/
theorem underlyingIsomorphic_affine_or_infinite_of_jonesIndex_eq_four_proved {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (_hyp : M.IsHyperfiniteB) (hNM : N ≤ M)
    (hind : VonNeumannAlgebra.jonesIndex N M = 4) :
    (∃ (V : Type) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N M Γ) ∧
      ∀ (V : Type v) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N M Γ →
        ((∃ n, 1 ≤ n ∧ Γ.UnderlyingIsomorphic (affineDynkinA n)) ∨
            (∃ n, 4 ≤ n ∧ Γ.UnderlyingIsomorphic (affineDynkinD n)) ∨
            Γ.UnderlyingIsomorphic affineDynkinE6 ∨ Γ.UnderlyingIsomorphic affineDynkinE7 ∨
            Γ.UnderlyingIsomorphic affineDynkinE8) ∨
          (Γ.UnderlyingIsomorphic dynkinAInfty ∨ Γ.UnderlyingIsomorphic dynkinAInftyInfty ∨
            Γ.UnderlyingIsomorphic dynkinDInfty) := by
  refine ⟨exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM hNM
    (hind.trans_ne (by norm_num)), fun V Γ hΓ => ?_⟩
  exact (isExtended_or_isInfinite_of_jonesIndex_eq_four hΓ hind).imp
    (fun h => h.underlyingIsomorphic) fun h => h.underlyingIsomorphic

end Subfactor
