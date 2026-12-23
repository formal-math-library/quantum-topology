/-
Uniqueness of prime decompositions of oriented three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Counting
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Equivalent
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.FromSum
import Canon.Bridge.Proofs.KneserMilnor.WellDefined
import Canon.TopManifold.PrimeDecomposition.Proofs.Irreducible
import Canon.TopManifold.PrimeDecomposition.Statements

/-!
# Uniqueness of prime decompositions

The two lists give two decompositions of the manifold by spheres, which are equivalent, and the
invariants of a decomposition count the members of the list.
-/

universe u

namespace TopManifold

/-- The oriented connected sum does not depend on the choices, and if a compact connected oriented
3-manifold other than the sphere, with no sphere in its boundary, is an iterated connected sum of
two lists of primes, the lists agree up to order and orientation-preserving homeomorphism.

Route: the source gives no proof and refers to Kneser, Haken and Milnor.  Two sums of the same
manifolds are homeomorphic by `KneserMilnor.homeomorphic_of_isConnectedSum`.  For the second part,
primes are irreducible or products of a circle and a sphere, Lemma 3.13 of Hempel, by
`isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved`.  Each list gives a
decomposition by spheres whose count of spheres less pieces plus one is the number of products of
a circle and a sphere and whose pieces are capped by the irreducible members
(`KneserMilnor.exists_decomposition_of_isIterated`).  Two decompositions have the same invariants
(`KneserMilnor.IsDecomposition.isEquivalent`): spheres are smoothed
(`KneserMilnor.exists_smoothing_family`) and slid to a regular system, which is cut at innermost
circles (`KneserMilnor.exists_innermost_cut`) until it misses the spheres of the other family, the
invariants being kept at each cut.  Counting gives the permutation
(`KneserMilnor.exists_equiv_of_counts`).  The hypotheses that the manifold is not the sphere and
that its boundary has no spheres are not used. -/
theorem isIteratedConnectedSum_unique_proved :
    (∀ A B P P' : OrientedManifold.{u} 3, CompactSpace A.carrier → ConnectedSpace A.carrier →
      CompactSpace B.carrier → ConnectedSpace B.carrier →
      IsConnectedSum A B P → IsConnectedSum A B P' → P.Homeomorphic P') ∧
    ∀ (M : OrientedManifold.{u} 3) [CompactSpace M.carrier] [ConnectedSpace M.carrier],
      ¬ Nonempty (M.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      (∀ x ∈ boundary 3 M.carrier, ¬ Nonempty (↥(connectedComponentIn (boundary 3 M.carrier) x)
        ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      ∀ L L' : List (OrientedManifold.{u} 3), L ≠ [] → L' ≠ [] →
      (∀ P ∈ L ++ L', CompactSpace P.carrier ∧ ConnectedSpace P.carrier ∧
        ¬ Nonempty (P.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧ IsPrime P ∧
        ∀ x ∈ boundary 3 P.carrier, ¬ Nonempty (↥(connectedComponentIn (boundary 3 P.carrier) x)
          ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      IsIteratedConnectedSum L M → IsIteratedConnectedSum L' M →
      ∃ σ : Fin L.length ≃ Fin L'.length, ∀ i, (L.get i).Homeomorphic (L'.get (σ i)) := by
  refine ⟨fun A B P P' _ _ _ _ => KneserMilnor.homeomorphic_of_isConnectedSum,
    fun M _ _ _hM _hbd L L' hL hL' hP h h' => ?_⟩
  have hI : ∀ P ∈ L ++ L', Manifold3.IsIrreducible P.carrier ∨
      Nonempty (P.carrier ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro P hPm
    obtain ⟨_, _, -, hprime, -⟩ := hP P hPm
    exact isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved P hprime
  obtain ⟨F, hF, heF, hcF⟩ := KneserMilnor.exists_decomposition_of_isIterated L M hL
    (fun P hPm => hI P (List.mem_append_left _ hPm)) h
  obtain ⟨G, hG, heG, hcG⟩ := KneserMilnor.exists_decomposition_of_isIterated L' M hL'
    (fun P hPm => hI P (List.mem_append_right _ hPm)) h'
  obtain ⟨he, hc⟩ := hF.isEquivalent hG
  refine KneserMilnor.exists_equiv_of_counts L L'
    (fun P hPm => ⟨(hP P hPm).2.2.1, hI P hPm⟩) (by exact_mod_cast heF ▸ heG ▸ he) fun Y hY => ?_
  rw [← hcF Y hY, ← hcG Y hY]
  exact hc Y hY

end TopManifold
