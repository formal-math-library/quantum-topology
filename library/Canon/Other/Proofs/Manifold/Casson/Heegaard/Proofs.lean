import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Counting
import Canon.Other.Proofs.Manifold.Casson.Basic.Proofs
import Canon.Other.Proofs.Manifold.Casson.Basic
import Canon.Other.Proofs.Manifold.Casson.Heegaard

/-!
# The Casson invariant from a Heegaard splitting: proof
-/

noncomputable section

namespace Canon

open CassonHeegaard

-- `ℂ` as a normed ring comes from its field structure, as in the statement
attribute [local instance high] NormedField.toNormedCommRing

/-- **Casson's description of his invariant.**

Route: the classical one is followed for the change of the count under surgery: surgery with
coefficient `±1` on the boundary of a surface of genus one in the Heegaard surface reglues by a
twist, and the count changes by an explicit degree, which is the second derivative of the
Alexander polynomial (`CassonHeegaard.IsSplittingPair.intersectionNumber_twistRight`,
`CassonHeegaard.secondDerivAtOne_eq_twistDet`). The count does not depend on the isotopy
(`CassonHeegaard.IsSplittingPair.intersectionNumber_eq`), the marking
(`CassonHeegaard.intersectionNumber_eq_of_markings`) or, by the theorem of Reidemeister and Singer
(`IsHeegaardSplitting.iff_of_moves`, with
`CassonHeegaard.IsStabilisation.exists_intersectionNumber_eq_neg`), the splitting.
Departure: Casson's invariant exists beforehand (`existsUnique_cassonInvariant_proved`), and the
count is compared with it by induction along self-crossing switches of a surgery link, which reach
every homology sphere from the sphere (`CassonHeegaard.eq_sphere_of_thickSurface`), so the general
surgery formula for the count is not needed. -/
theorem cassonInvariant_heegaard_proved :
    (∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam) ∧
    ∀ lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam →
      ∀ (M : OrientedHomologySphere) (g : ℕ) (U V : Set M.carrier),
        IsHeegaardSplitting g U V →
          Nonempty (HeegaardMarking M.orientation g U V) ∧
          ∀ m : HeegaardMarking M.orientation g U V,
            handlebodyImage m.leftWord ⊆ surfaceRepresentations g ∧
            handlebodyImage m.rightWord ⊆ surfaceRepresentations g ∧
            IsCompact (handlebodyImage m.leftWord ∩ handlebodyImage m.rightWord) ∧
            (∃ Φ n, IsEquivariantIsotopy Φ ∧
              HasIntersectionNumber m.leftWord m.rightWord Φ n) ∧
            ∀ Φ n, IsEquivariantIsotopy Φ →
              HasIntersectionNumber m.leftWord m.rightWord Φ n →
                2 * lam M = (-1) ^ g * n :=
  ⟨existsUnique_cassonInvariant_proved.2, fun _ hlam M g U V hs =>
    ⟨nonempty_heegaardMarking M.orientation hs, fun m =>
      have h := m.isSplittingPair
      ⟨h.handlebodyImage_left_subset, h.handlebodyImage_right_subset, h.isCompact_inter,
        (let ⟨n, Φ, hn⟩ := h.exists_hasIntersectionNumber; ⟨Φ, n, hn.2.1, hn⟩),
        fun _ _ _ hn =>
          h.intersectionNumber_eq hn ▸ CassonHeegaard.isCountedEverywhere hlam M g U V m⟩⟩⟩

end Canon

end
