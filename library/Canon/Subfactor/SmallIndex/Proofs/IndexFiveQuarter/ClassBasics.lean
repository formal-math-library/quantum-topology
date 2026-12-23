import Canon.Lemmas.LambdaLattice.DualShift
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Canon.Subfactor.SmallIndex.Proofs.Izumi2221Duality

/-!
# Classes of lattices given by their graphs

A class of λ-lattices is given by a test on a state of the pair of graphs truncated at some depth
(`FarTopology.Subfactor.HasLeaf`). The class of the duals of a class inherits that its members
are isomorphic (`FarTopology.Subfactor.isomorphic_of_isomorphic_dual`).

## Main results

* `FarTopology.Subfactor.HasLeaf.isomorphic`: a rigid test gives a class of isomorphic lattices.
* `FarTopology.Subfactor.isomorphic_of_isomorphic_dual`: duals determine lattices.
-/

open LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subfactor

open _root_.Subfactor _root_.Subfactor.Gap

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- The pair of graphs of the lattice has a truncation from the base whose state passes the
test `p`. -/
def HasLeaf (p : List LevelUnits → Bool) (L : LambdaLattice 𝔄) : Prop :=
  ∃ (hst : L.IsStandard) (lv : ℕ → List L.PrincipalVertex)
    (lv' : ℕ → List L.dual.PrincipalVertex) (s : List LevelUnits),
    IsTruncationFrom (depthMatching L hst) 0 lv lv' s ∧ p s = true

/-- When the states that pass a test determine the lattice, two lattices with such a state are
isomorphic. -/
theorem HasLeaf.isomorphic {p : List LevelUnits → Bool} {L : LambdaLattice 𝔄}
    {L' : LambdaLattice 𝔅} (h : HasLeaf p L) (h' : HasLeaf p L')
    (hp : ∀ (hst : L.IsStandard) (hst' : L'.IsStandard) (lv : ℕ → List L.PrincipalVertex)
      (lv' : ℕ → List L.dual.PrincipalVertex) (ll : ℕ → List L'.PrincipalVertex)
      (ll' : ℕ → List L'.dual.PrincipalVertex) (s s' : List LevelUnits),
      IsTruncationFrom (depthMatching L hst) 0 lv lv' s →
      IsTruncationFrom (depthMatching L' hst') 0 ll ll' s' → p s = true → p s' = true →
      L.Isomorphic L') : L.Isomorphic L' := by
  obtain ⟨hst, lv, lv', s, ht, hs⟩ := h
  obtain ⟨hst', ll, ll', s', ht', hs'⟩ := h'
  exact hp hst hst' lv lv' ll ll' s s' ht ht' hs hs'

/-- Lattices with isomorphic duals are isomorphic. -/
theorem isomorphic_of_isomorphic_dual {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
    (h : L.dual.Isomorphic L'.dual) : L.Isomorphic L' := by
  refine isomorphic_toCommutingSquareLattice_iff.1
    ((isDual_toCommutingSquareLattice_dual L).symm_of_tracial.isomorphic ?_)
  exact (isDual_toCommutingSquareLattice_dual L').symm_of_tracial.congr
    (isomorphic_toCommutingSquareLattice_iff.2 h.symm) (CommutingSquareLattice.Isomorphic.refl _)

end FarTopology.Subfactor
