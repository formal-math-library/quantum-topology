/-
Statement: compactness and generic smoothness of the Seiberg-Witten moduli spaces.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Manifold.ChernSquare
import Canon.Manifold.ClosedSignature
import Canon.Manifold.SmoothFormTopology
import Canon.SeibergWitten.Four.Moduli

/-!
# The structure of Seiberg-Witten moduli spaces

On a closed connected oriented Riemannian four-manifold the moduli space of every smooth
self-dual perturbation is compact, and for a dense set of perturbations its irreducible part is a
smooth manifold of dimension `(c₁(L)² - 2χ(X) - 3σ(X)) / 4`, empty when this is negative.
-/

open Bundle Module
open scoped Manifold ContDiff

namespace Manifold.SpincStructureFour

/-- **The structure theorem for Seiberg-Witten moduli spaces.**  Let `X` be a closed connected
oriented Riemannian four-manifold with a spin-c structure `S`.  The moduli space of every smooth
self-dual real two-form `η` is compact.  Unitary connections on the determinant line `L` exist,
an integer `d` satisfies `4d = c₁(L)² - 2χ(X) - 3σ(X)`, and the smooth self-dual perturbations
for which the moduli space has empty irreducible part if `d < 0`, and is a Hausdorff
second countable smooth manifold of dimension `d` in its moduli structure if `d ≥ 0`, are dense
among all of them for the `C^∞` topology.

Catalogue: qt-thm-w-step-seiberg-witten-moduli-spaces -/
theorem compactSpace_moduliSpace_and_dense_setOf_smooth {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡 4) x))
    (o : Orientation (𝓡 4) X) (S : SpincStructureFour g o) :
    (∀ η : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ,
        IsSmoothForm (𝓡 4) η → IsSelfDual g o η → CompactSpace (S.moduliSpace η)) ∧
      ∃ d : ℤ, Nonempty (DeterminantConnection S) ∧
        (∀ A : DeterminantConnection S, A.lineConnection.IsChernSquare o
          (4 * (d : ℝ) + 2 * (AlgebraicTopology.eulerCharacteristic X : ℝ) +
            3 * (signature 1 o : ℝ))) ∧
        @Dense {η : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ //
            IsSmoothForm (𝓡 4) η ∧ IsSelfDual g o η}
          (TopologicalSpace.induced Subtype.val (smoothFormTopology (𝓡 4) X ℝ 2))
          {η | (d < 0 → IsEmpty (S.irreducibleModuliSpace η.1)) ∧
            (0 ≤ d → T2Space (S.irreducibleModuliSpace η.1) ∧
              SecondCountableTopology (S.irreducibleModuliSpace η.1) ∧
              ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d.toNat)) (S.irreducibleModuliSpace η.1),
                IsManifold (𝓡 d.toNat) ∞ (S.irreducibleModuliSpace η.1) ∧
                  S.IsSmoothModuliStructure η.1 d.toNat)} :=
  sorry

end Manifold.SpincStructureFour
