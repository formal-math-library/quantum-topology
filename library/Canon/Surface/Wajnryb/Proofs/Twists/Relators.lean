/-
The braid relators hold for left-handed Dehn twists.
-/
import Canon.Surface.Wajnryb.Proofs.Twists.Braid
import Canon.Surface.Wajnryb.Proofs.Twists.Commute

/-!
# Braid relators of a family of curves

Twists about disjoint curves commute and twists about curves crossing once braid, so a
homomorphism that sends each generator to the left-handed twist about its curve kills the
commutation and braid relators.

## Main results

* `Surface.braidRelators_subset_ker`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] {g : ℕ}

/-- A homomorphism that sends each generator to the left-handed twist about its simple closed
curve kills the braid relators of the family. -/
theorem braidRelators_subset_ker {Sg : ClosedOriented S g} {ι : Type*} {c : ι → Set S}
    {φ : FreeGroup ι →* HomeoMod Sg.orientation (∅ : Set S)}
    (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hφ : ∀ i, IsLeftDehnTwist Sg.orientation (c i) (φ (FreeGroup.of i))) :
    braidRelators c ⊆ φ.ker := by
  rintro r ⟨i, j, -, ⟨hd, rfl⟩ | ⟨hx, rfl⟩⟩
  · show φ _ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact (hφ i).commute (hφ j) (hc j) hd
  · show φ _ = 1
    rw [map_mul, map_inv, map_mul, map_mul, map_mul, map_mul, mul_inv_eq_one]
    exact (hφ i).braid (hφ j) (hc i) (hc j) hx

end Surface
