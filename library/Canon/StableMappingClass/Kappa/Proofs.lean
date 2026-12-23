/-
Mumford's conjecture on the stable rational cohomology of mapping class groups: proof.
-/
import Canon.StableMappingClass.Kappa.Statements
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.Existence
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.KappaHom
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.Bound

/-!
# Mumford's conjecture: proof

The kappa classes are independent in the range of stability and the cohomology there is no larger
than the polynomials on them.

## Main results

* `StableMappingClass.mumfordConjecture_proved`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Mumford's conjecture (Madsen–Weiss).**

Route: the published proofs show that a map from the stable classifying space to an infinite loop
space is a homology isomorphism and carries the classes along it.  Here the two halves are proved
apart.  The classes exist and are unique by `existsUnique_isKappaClass`; they are algebraically
independent in the range by `eq_zero_of_evenEval_isKappaClass`, by additivity under boundary sums
from their non-vanishing `Kappa.exists_nonvanishing_kappaFamily`, for which the surface bundles
with large classes of the literature are replaced by the relation of threefold covers
`Kappa.cupPow_eq_zero_of_closedKappa`.  The dimensions are bounded by
`UpperBound.rank_groupCohomology_mod_le`: the classifying space of the cobordism category is
`cobordismClassifyingSpace_areWeaklyEquivalent_infiniteLoop_proved`, that of the subcategory with
positive boundary the same by `PositiveBoundary.isWeakEquivalence_positiveClassifyingMap`, group
completion is `GroupCompletion.Tower.exists_isHomologyIso_loops`, Earle–Eells is
`EarleEells.fillsDiffeoFamilies_of_isOfType`, Harer stability is `Tower.isExactInRange` with
`bijective_trivialMap_of_apply_mk`, and of the rational homology of the loop space only the bound
`RationalLoop.HasSmallSpheres.rank_homol_le` is used.

Catalogue: qt-thm-w-step-stable-rational-cohomology-of-mapping-class-groups -/
theorem mumfordConjecture_proved (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} (hg : 2 ≤ g)
    (hS : Surface.IsOfType S g 1 0) :
    (∀ i : ℕ, 1 ≤ i → ∃! κ, IsKappaClass o g i κ) ∧
    ∀ κ : (j : ℕ) →
        groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * (j + 1)),
      (∀ j, IsKappaClass o g (j + 1) (κ j)) →
      ∃ Φ : (d : ℕ) →
          MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) d →ₗ[ℚ]
            groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) d,
        ((∀ (p : ℕ) (a : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) p),
            groupCohomology.trivialCup p 0 a
              (Φ 0 ⟨1, MvPolynomial.isWeightedHomogeneous_one ℚ _⟩) = a) ∧
          (∀ j, Φ (2 * (j + 1))
              ⟨MvPolynomial.X j,
                MvPolynomial.isWeightedHomogeneous_X ℚ (fun j : ℕ => 2 * (j + 1)) j⟩ = κ j) ∧
          ∀ (m n : ℕ)
            (p : MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) m)
            (q : MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) n),
            Φ (m + n) ⟨(p : MvPolynomial ℕ ℚ) * q,
                MvPolynomial.IsWeightedHomogeneous.mul p.2 q.2⟩ =
              groupCohomology.trivialCup m n (Φ m p) (Φ n q)) ∧
        ∀ d, 3 * d + 3 ≤ g → Function.Bijective (Φ d) :=
  have := hS.compactSpace
  have := hS.t2Space
  ⟨fun i _ => existsUnique_isKappaClass hS hg i, exists_kappaHom_bijective hS hg
    fun _ hd => UpperBound.rank_groupCohomology_mod_le o hS hd⟩

end StableMappingClass
