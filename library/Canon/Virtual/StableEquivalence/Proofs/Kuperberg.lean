import Canon.Bridge.Proofs.Virtual.Irreducible
import Canon.Virtual.StableEquivalence.Statements

/-!
# Irreducible representatives of links in thickened surfaces: proof

Destabilisation and the diffeomorphisms keeping the lower boundary below bring every pair down to
an irreducible one.  For the moves keeping the lower boundary below the irreducible pair is
unique; as a destabilisation can be turned upside down on a clopen part of the surface, it is
unique for all orientation-preserving diffeomorphisms of pairs too.
-/

open scoped Manifold ContDiff

namespace Virtual

open SurfaceLink in
/-- **Irreducible representatives exist and are unique.**

Route: every pair descends to an irreducible one (`exists_descent`).  An orientation-preserving
diffeomorphism of pairs is the turn of some components of the surface followed by one keeping the
lower boundary below (`exists_flipOn_isIsomorphic`), and turns are carried along a descent to an
irreducible pair (`exists_flipOn_descent`).  This reduces uniqueness to the moves keeping the lower
boundary below (`isIsomorphic_of_stablyEquivalent`), which is the second claim of the statement and
is `Canon.kuperberg_irreducible_representative_proved` for oriented links, moved to links as
subsets.
Departure: the source compresses two destabilisation annuli along each other.  Here the diagrams of
two irreducible links of one class are joined by moves of paired points of no greater complexity
(`PairedPoints.exists_path_complexity_le_max`); along these moves the projection stays cellular and
each move is an isotopy (`LinkInThickenedSurface.exists_isIsotopic_of_adjacent`), and cellular links
with one diagram are isomorphic (`LinkInThickenedSurface.isIsomorphic_of_isCellular`). -/
theorem kuperberg_unique_irreducible_representative_proved :
    (∀ P : SurfaceLink, ∃ Q : SurfaceLink, P.StablyEquivalent Q ∧ Q.IsIrreducible) ∧
    (∀ Q Q' : SurfaceLink, Q.IsIrreducible → Q'.IsIrreducible → Q.StablyEquivalent Q' →
      Q.IsIsomorphic Q') ∧
    ∀ Q Q' : SurfaceLink, Q.IsIrreducible → Q'.IsIrreducible →
      Relation.EqvGen (fun A B : SurfaceLink => A.StablyEquivalent B ∨
        (A.orientation.prod (Manifold.Orientation.icc 0 1)).DiffeomorphicPairs
          (B.orientation.prod (Manifold.Orientation.icc 0 1)) A.link.carrier B.link.carrier)
        Q Q' →
      (Q.orientation.prod (Manifold.Orientation.icc 0 1)).DiffeomorphicPairs
        (Q'.orientation.prod (Manifold.Orientation.icc 0 1)) Q.link.carrier Q'.link.carrier := by
  refine ⟨fun P => ?_, fun _ _ hQ hQ' h => isIsomorphic_of_stablyEquivalent hQ hQ' h,
    fun Q Q' hQ hQ' h => exists_diffeomorph_of_eqvGen hQ hQ' ?_⟩
  · obtain ⟨Q, hQ, hd⟩ := exists_descent P
    exact ⟨Q, stablyEquivalent_of_descent hd, hQ⟩
  · clear hQ hQ'
    induction h with
    | rel A B h =>
      rcases h with h | h
      · exact h.mono fun _ _ h => h.imp_left fun ⟨Φ, hΦ, _, hl⟩ => ⟨Φ, hΦ, hl⟩
      · exact .rel _ _ (.inl h)
    | refl A => exact .refl A
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end Virtual
