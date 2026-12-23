import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ThirdQuotientLeaf
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ClassBasics

/-!
# The class of the third quotient is rigid

The phase of the connection is read on the lattice with the rows exchanged, where standardness
makes it a sign; duals determine lattices.

## Main results

* `FarTopology.Subfactor.isomorphic_of_thirdQuotientLeaf`: two standard lattices with the graphs
  of the third quotient are isomorphic.
-/

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

noncomputable section

namespace FarTopology.Subfactor

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- **Two standard lattices with the leaf of the third quotient are isomorphic.** -/
theorem isomorphic_of_thirdQuotientLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : thirdQuotientLeaf s = true)
    (hs' : thirdQuotientLeaf s' = true) : L.Isomorphic L' :=
  isomorphic_of_isomorphic_dual (dual_isomorphic_of_thirdQuotientLeaf hst hst' h h' hs hs')

end FarTopology.Subfactor

end
