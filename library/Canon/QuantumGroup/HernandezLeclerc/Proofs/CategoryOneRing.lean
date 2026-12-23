/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.GrothendieckRing
import Canon.QuantumGroup.HernandezLeclerc.Statements

/-!
# The Grothendieck ring of `C_1` is a cluster algebra: proof

The isomorphism from the characters, with the existence of tensor products of type 1 modules.
-/

noncomputable section

open Cluster MvPolynomial SkewSymmetrizableSeed

namespace QuantumGroup

namespace QuantumAffine

variable {n : ℕ} (C : CartanDatum (Fin n)) (q : ℂˣ) (I₀ : Finset (Fin n))

/-- **Hernandez–Leclerc**: the Grothendieck ring of `C_1` is a cluster algebra.

Route: the source compares two polynomial rings. The Grothendieck ring is polynomial in the
fundamental modules by the theory of q-characters, which are injective
(`QuantumGroup.QuantumAffine.exists_injective_addMonoidHom_qCharacter`): membership of `C_1` is read
off the dominant monomials (`QuantumGroup.QuantumAffine.isInCategoryC_iff_dominant`), and the kernel
of the screening operators gives the closure properties and the generation
(`QuantumGroup.QuantumAffine.mem_range_aeval_of_dominant_monomials`). The cluster algebra is
polynomial in the cluster and the neighbouring new variables (`Cluster.range_neighbourHom`). The
T-system (`QuantumGroup.QuantumAffine.qCharacter_tSystem`) identifies the frozen variables. That a
cluster algebra of Dynkin type has finitely many cluster variables, by Fomin and Zelevinsky, is
`Cluster.SemifieldSeed.finite_setOf_reachable`. Departure: for the second ring the source cites the
standard monomials of an acyclic cluster algebra; here it comes from the Laurent phenomenon
(`Cluster.SemifieldSeed.mem_laurentRing_of_reachable`) at the seed and at its neighbours and from
least exponents for the frozen variables. -/
theorem exists_classRingIso_categoryC_one_proved (hADE : C.IsADE)
    (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, (-hernandezLeclercMatrix C.cartan I₀))
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    (∀ (N M P : TypeOneModule C q) (f : N →ₗ[QuantumAffine C q] M)
      (g : M →ₗ[QuantumAffine C q] P), Function.Injective f → Function.Surjective g →
        Function.Exact f g → (mem M ↔ mem N ∧ mem P)) ∧
    HasFiniteClusterType S C.cartan ∧
    ∃ Φ : clusterSubring S →+ RepGroup C q, IsClassRingIso C q mem Φ ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V :=
  exists_classRingIso_categoryC_one_of_exists_isTensorProduct hADE.2 hsimple hADE.1.1 hI₀ hq
    fun V W => exists_isTensorProduct hADE.2 hsimple hq V W

end QuantumAffine

end QuantumGroup
