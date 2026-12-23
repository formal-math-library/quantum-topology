import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.RTwoTorsionCharge
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase
import Canon.Other.Proofs.Manifold.Torsion.CanonicalOrientation
import Canon.Other.Proofs.Manifold.Torsion.StiefelField
import Canon.Other.Proofs.Manifold.Torsion.Turaev
import Canon.Other.Proofs.QuantumInvariant.CGP.PhaseCharacter
import Canon.Other.Proofs.QuantumInvariant.CGP.RTwo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The invariant at `r = 2` is Turaev's refined torsion: the proof
-/

noncomputable section

open scoped Manifold ContDiff
open Topology

namespace Canon

/-- The invariant at `r = 2` times the phase factor is the refined torsion.

Route: existence of a presentation by `ColouredTriple.exists_isRenormalizedTwo_ofClosed` and the
value on it by `IsRenormalizedTwo.exists_closedFormula`; existence of charges by
`Link.IsSurgeryGluing.exists_hasCharge`, read as Chern vectors by `chernVectorOfCharge`; the
symmetry of the Alexander–Conway function by `Link.IsAlexanderConwayFunction.apply_neg`; the first
Betti number of a surgery by
`SpatialFramedLink.IsSurgeryPresentation.toNat_bettiNumber_add_sigma`; the independence of formula
(27) by `SpatialFramedLink.IsSpincPhase.unique`, proved on two presentations in general position
instead of cited; the surgery formula of the torsion by
`SpatialFramedLink.IsMeridianLift.isTuraevTorsion_of_hasCharge`, proved by cutting along the new
cores instead of cited; that `z` has one value follows from the uniqueness of the torsion and of
the phase. -/
theorem turaevTorsion_eq_renormalizedTwo_proved {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] [CWComplex (Set.univ : Set M)]
    [RelCWComplex.Finite (Set.univ : Set M)] (o : ManifoldOrientation (𝓡 3) M)
    (T : SmoothTriangulation 3 M) (e : EulerStructure M) (u : NonsingularVectorField 3 M)
    (he : T.Corresponds e u) (η : HomologyOrientation M)
    (hη : IsCanonicalHomologyOrientation o η) (x : M)
    (c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hc : c ≠ 0) :
    ∃ z q : ℂ,
      (∀ z', (∃ (D : SurgeryRibbonDiagram 2)
          (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (L : SpatialFramedLink),
          (ColouredTriple.ofClosed ⟨M, o⟩ c).IsRenormalizedTwo D g L z') ↔ z' = z) ∧
        (∀ q', (∃ (L : SpatialFramedLink)
            (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → M)
            (σ : Fin L.numComponents → ℝ × ℂ → M) (k : Fin L.numComponents → ℤ),
            L.toLink.IsSurgeryGluing o τ ψ σ ∧ L.IsSpincPhase o τ ψ σ u k c q') ↔
              q' = QuotientAddGroup.mk q) ∧
          ∀ t, IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom x))) e η t ↔ t = z * Complex.exp
            (Real.pi * Complex.I / 2 *
            (1 + (Module.finrank ℤ (singularHomology 1 M) : ℂ) + 4 * q)) :=
  exists_isRenormalizedTwo_eq_torsion o e u η x c hc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h _ h' => h.unique h')
    fun _ _ _ _ _ _ _ hτ hk ha ha' hf =>
      ha.isTuraevTorsion_of_hasCharge T he hη x hc hτ hk ha' hf

end Canon
