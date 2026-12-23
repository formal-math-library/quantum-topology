import Canon.Subfactor.ADE.Statements
import Canon.Lemmas.Graph.SmallNorm.Dynkin
import Canon.Subfactor.ADE.Proofs.Shapes

/-!
# Principal graphs of subfactors of index below four: proof

The principal graph of a subfactor of index below `4` is connected, locally finite and without
loops, and `‖Γ‖² ≤ [M : N] < 4`; by Smith's theorem it is a Dynkin diagram.
-/

open scoped ENNReal

namespace Subfactor

open PointedGraph

universe u v

/-- **Principal graphs in index below 4.**

Route: existence of the principal graph is `Subfactor.exists_isPrincipalGraph_of_isSimpleRing`,
moved to a vertex type in `Type` by countability
(`Subfactor.exists_isPrincipalGraph_of_jonesIndex_ne_top`); connectedness is
`Subfactor.IsPrincipalGraph.connected`; the inequality `‖Γ‖² ≤ [M : N]` is
`Subfactor.sq_graphNorm_le_jonesIndex_of_isPrincipalGraph`; the classification of the connected
graphs of norm less than `2` is `SmallNormGraph.finite_of_graphNorm_lt`, translated to the
diagrams by `SmallNormGraph.Finite.underlyingIsomorphic`. The graph has at least two vertices
(`Subfactor.exists_ne_base`), so `A₁` does not occur. Hyperfiniteness is not used. -/
theorem underlyingIsomorphic_ade_of_jonesIndex_lt_four_proved {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (_hyp : M.IsHyperfiniteB) (hNM : N ≤ M)
    (hind : VonNeumannAlgebra.jonesIndex N M < 4) :
    (∃ (V : Type) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N M Γ) ∧
      ∀ (V : Type v) (Γ : PointedGraph V), VonNeumannAlgebra.IsPrincipalGraph N M Γ →
        (Finite V ∧ Γ.IsConnected ∧ ∀ a b, Γ.adj a b ≤ 1) ∧
          ((∃ n, 2 ≤ n ∧ Γ.UnderlyingIsomorphic (dynkinTypeA n)) ∨
            (∃ n, 4 ≤ n ∧ Γ.UnderlyingIsomorphic (dynkinTypeD n)) ∨
            Γ.UnderlyingIsomorphic (dynkinTypeE 6) ∨ Γ.UnderlyingIsomorphic (dynkinTypeE 7) ∨
            Γ.UnderlyingIsomorphic (dynkinTypeE 8)) := by
  refine ⟨exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM hNM (ne_top_of_lt hind),
    fun V Γ hΓ => ?_⟩
  have hshape := isDynkin_of_jonesIndex_lt_four hΓ hind
  refine ⟨⟨finite_of_isDynkin hshape, connected_support_of_isPrincipalGraph hΓ,
    adj_le_one_of_isDynkin hshape⟩, ?_⟩
  rcases hshape.underlyingIsomorphic with ⟨n, hn, h⟩ | h | h | h | h
  · refine .inl ⟨n, ?_, h⟩
    by_contra hn2
    obtain rfl : n = 1 := by omega
    obtain ⟨w, hw⟩ := exists_ne_base hΓ
    obtain ⟨e, -⟩ := h
    exact hw (e.injective (Fin.ext (by omega)))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

end Subfactor
