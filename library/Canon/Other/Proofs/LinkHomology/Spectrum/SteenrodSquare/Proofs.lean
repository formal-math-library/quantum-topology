import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomologyModTwo
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.TorusKnotSquare
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovSpectrum
import Canon.Other.Proofs.LinkHomology.Spectrum.MooreWedge
import Canon.Other.Proofs.LinkHomology.Spectrum.SteenrodSquare

/-!
# Proof that the second Steenrod square is non-trivial on the Khovanov homology of `T(3, 4)`
-/

namespace Canon.LinkHomology

open ModTwoCochain TorusKnotPart LinkDiagram

/-- The second Steenrod square on Khovanov spectra.

Route: the spectra exist by the existence of Khovanov functors of either pair
(`exists_isKhovanovFunctor_pair`) and of refinements; their cohomology is computed cellularly
(`nonempty_cohomologyModTwo_khovanovSpectrum_equiv`); the invariance is Lipshitz and Sarkar's
theorem read in cohomology (`exists_equiv_steenrodSqTwo_of_isIsotopic`). The value on `T(3, 4)`
is not taken from their general formula: a subfunctor of a quotient of the degree-eleven functor
of one diagram has forty-eight generators, is refined by constant nested intervals, and there the
cup-one square of a cocycle is computed on straight simplices
(`hasSquare_torusThreeFour`). A space with a non-zero square is not a wedge of Moore spectra. -/
theorem khovanovSpectrum_steenrodSqTwo_torusKnot_proved :
    (∀ L : Link, ∃ D : LinkDiagram, D.IsPlanar ∧ D.Represents L) ∧
    (∀ (D : LinkDiagram), D.IsPlanar → ∀ j : ℤ,
      (∀ left : Bool, ∃ (F : BurnsideCubeFunctor D.numCrossings) (k : ℕ),
        IsKhovanovFunctor D {j} F left ∧ D.numCrossings < k ∧ Nonempty (SpatialRefinement F k)) ∧
      ∀ (left : Bool) (F : BurnsideCubeFunctor D.numCrossings)
        (hF : IsKhovanovFunctor D {j} F left) (k : ℕ),
        D.numCrossings < k → ∀ r : SpatialRefinement F k,
          (∀ i : ℤ, Nonempty ((khovanovSpectrum hF r).cohomologyModTwo i ≃ₗ[ZMod 2]
            khovanovHomology (ZMod 2) D i j)) ∧
          ∀ (D' : LinkDiagram), D'.IsPlanar → ∀ (L L' : Link),
            D.Represents L → D'.Represents L' → L.IsIsotopic L' →
              ∀ (left' : Bool) (F' : BurnsideCubeFunctor D'.numCrossings)
                (hF' : IsKhovanovFunctor D' {j} F' left')
                (k' : ℕ), D'.numCrossings < k' → ∀ r' : SpatialRefinement F' k',
                  ∃ e : ∀ i : ℤ, (khovanovSpectrum hF r).cohomologyModTwo i ≃ₗ[ZMod 2]
                      (khovanovSpectrum hF' r').cohomologyModTwo i,
                    ∀ i x, e (i + 2) ((khovanovSpectrum hF r).steenrodSqTwo i x) =
                      (khovanovSpectrum hF' r').steenrodSqTwo i (e i x)) ∧
    ∀ (D : LinkDiagram), D.IsPlanar →
      D.Represents (torusKnot 3 4 ⟨-1, 1, by norm_num⟩).1 →
        ∀ (left : Bool) (F : BurnsideCubeFunctor D.numCrossings)
          (hF : IsKhovanovFunctor D {11} F left) (k : ℕ), D.numCrossings < k →
            ∀ r : SpatialRefinement F k, (khovanovSpectrum hF r).steenrodSqTwo 2 ≠ 0 ∧
              ¬ IsWedgeOfMooreSpectra (khovanovSpectrum hF r) := by
  refine ⟨fun L => ?_, fun D hD j => ⟨fun left => ?_, fun left F hF k hk r => ⟨?_, ?_⟩⟩, ?_⟩
  · obtain ⟨D, hL⟩ := Link.exists_represents L
    exact ⟨D, LinkDiagram.Represents.isPlanar hL, hL⟩
  · obtain ⟨F, hF⟩ := exists_isKhovanovFunctor_pair hD {j} left
    exact ⟨F, _, hF, Nat.lt_succ_self _, nonempty_spatialRefinement F (Nat.le_succ _)⟩
  · exact fun i => nonempty_cohomologyModTwo_khovanovSpectrum_equiv hD hF hk r i
  · intro D' hD' L L' hL hL' hiso left' F' hF' k' hk' r'
    exact exists_equiv_steenrodSqTwo_of_isIsotopic hD hD' hL hL' hiso hF hk r hF' hk' r'
  · intro D hD hL left F hF k hk r
    obtain ⟨F₀, hF₀⟩ := exists_isKhovanovFunctor_pair isPlanar_torusThreeFour {11} false
    obtain ⟨r₀⟩ := nonempty_spatialRefinement F₀ (Nat.le_succ torusThreeFour.numCrossings)
    have hne := steenrodSqTwo_ne_zero_of_hasSquare hF₀ r₀ (i := 2)
      (m := 2 + (torusThreeFour.numCrossings + 1))
      (by rw [numNegative_torusThreeFour]; push_cast)
      (hasSquare_torusThreeFour hF₀ (Nat.lt_succ_self _) r₀)
    exact steenrodSqTwo_ne_zero_of_exists (represents_torusThreeFour _) isPlanar_torusThreeFour hF₀
      (Nat.lt_succ_self _) r₀ hne hD hL hF hk r

end Canon.LinkHomology
