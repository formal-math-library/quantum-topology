import Canon.Other.Proofs.StableHomotopy.SpherePartition
import Canon.Other.Proofs.StableHomotopy.AndersonDual
import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualExists
import Canon.Other.Proofs.Lemmas.StableHomotopy.CanonicalSplitting
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableRestrictionBijective

/-!
# Proof: stable theories are the theories of Type P
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

/-- Restriction along the stabilisation is a bijection onto the theories of Type P.

Route: Freed–Hopkins deduce Corollary 7.33 from Theorem 7.30. Its stabilisation sequence (7.6) is
`sphereToFibre` with `subsingleton_cofibre_sphereToFibre` and
`subsingleton_cofibre_sphereToStable`; the vanishing of the obstruction (7.31) is
`hom_cofibre_sphereToFibre_eq_zero` against `stableHomotopyMap_gammaTwist_trivialBorel`; the
contractibility (7.24) and the passage to stable maps (7.25) are the same for the cone of the map
to the colimit, `hom_cofibre_sphereToStable_eq_zero`; the universal property (5.17) of the
Anderson dual gives `IsAndersonDual.subsingleton_gammaTwist` and
`IsAndersonDual.isAddTorsionFree_gammaTwist`, and `exists_isAndersonDual` a model. Departure:
classes of maps are compared by orthogonality, `bijOn_comp_of_conditions`, rather than by mapping
spaces and stagewise obstructions. The splitting is `nonempty_splitting`. -/
theorem bijOn_restriction_isTypeP_proved (P : StableSymmetryType) (n : ℕ) (hn : 0 < n) :
    (∃ J : Spectrum, IsAndersonDual J) ∧
    Nonempty (P.Splitting (n - 1) n (StableSymmetryType.disjoint_last_auxiliary hn)) ∧
    ∀ J : Spectrum, IsAndersonDual J →
    ∀ σ : P.Splitting (n - 1) n (StableSymmetryType.disjoint_last_auxiliary hn), Set.BijOn
      (fun u : BorelHomotopyClasses (P.stableReflectionSpectrum hn)
          (gammaTwist (Action.trivial TwoGroup (J.shift (n + 1)))) =>
        (borelEquivalences TwoGroup).Q.map (P.reflectionStabilisation hn) ≫ u)
      Set.univ {F | σ.IsTypeP hn F} :=
  ⟨exists_isAndersonDual, P.nonempty_splitting _ _ _,
    fun _ hJ σ => σ.bijOn_restriction_isTypeP_of_isAndersonDual hn hJ⟩

end StableHomotopy

end Canon

end
