/-
Proofs: compactness and generic smoothness of the Seiberg-Witten moduli spaces.
-/
import Canon.SeibergWitten.Four.Moduli.Statements
import Canon.SeibergWitten.Four.Moduli.Proofs.VirtualDimension
import Canon.Manifold.SpincFour.Index.Proofs
import Canon.Lemmas.Manifold.SmoothFormTopology.SelfDualSpace
import Canon.Lemmas.SeibergWitten.Four.Compactness.Moduli
import Canon.Lemmas.SeibergWitten.Four.Regular.Dense
import Canon.Lemmas.SeibergWitten.Four.Slice.SmoothModuli

/-!
# Proof of the structure theorem for Seiberg-Witten moduli spaces

The monopoles of a smooth perturbation have representatives on the Coulomb slice that subconverge
in every order, so the moduli space is compact.  For a dense set of perturbations all irreducible
solutions on the slice are regular; the index of the equations there is one more than the virtual
dimension, so the irreducible part is a manifold of that dimension, empty when it is negative.
-/

open Bundle Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

/-- **The structure theorem for Seiberg-Witten moduli spaces.**

Route: the pointwise bound on spinors by the Weitzenböck formula,
`exists_forall_isMonopole_norm_sq_le`, the Coulomb gauge with bounded harmonic part,
`exists_slice_representative`, and elliptic bootstrapping of the equations on the slice give
compactness, `compactSpace_moduliSpace`.  In place of the universal moduli space and the
Sard–Smale theorem on completed spaces, regular perturbations are dense by the Baire property of
the smooth self-dual forms and Sard's theorem in finite dimensions,
`dense_setOf_forall_isRegularAt`, the perturbed linearisation being onto at irreducible solutions
by unique continuation, `exists_linearised_eq_add_param`.  The dimension is the index of the
linearised equations, from the index theorem of the Dirac operator, `index_diracOperator_proved`,
and Hodge theory, `exists_virtualDimension`; the manifold is the quotient of the regular zeros on
the slice by the residual gauge group, `exists_isManifold_zerosWith`. -/
theorem compactSpace_moduliSpace_and_dense_setOf_smooth_proved {X : Type} [TopologicalSpace X]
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
                  S.IsSmoothModuliStructure η.1 d.toNat)} := by
  refine ⟨fun η hη hsd => S.compactSpace_moduliSpace hη hsd, ?_⟩
  obtain ⟨A⟩ := S.nonempty_determinantConnection
  obtain ⟨d, hd, hindex⟩ := A.exists_virtualDimension fun q hq =>
    ((DeterminantConnection.index_diracOperator_proved g o S A).2.2 A.diracPlus q
      A.isDiracOperator_diracPlus hq).2.2
  refine ⟨d, ⟨A⟩, hd, SelfDualForms.dense_subtype
    (P := fun β => (d < 0 → IsEmpty (S.irreducibleModuliSpace β)) ∧
      (0 ≤ d → T2Space (S.irreducibleModuliSpace β) ∧
        SecondCountableTopology (S.irreducibleModuliSpace β) ∧
        ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d.toNat)) (S.irreducibleModuliSpace β),
          IsManifold (𝓡 d.toNat) ∞ (S.irreducibleModuliSpace β) ∧
            S.IsSmoothModuliStructure β d.toNat))
    (A.dense_setOf_forall_isRegularAt_equationAt.mono fun η hη => ⟨fun hneg => ?_, fun hpos => ?_⟩)⟩
  · refine A.isEmpty_irreducibleModuliSpace η.isSmooth η.isSelfDual ?_ hη
    exact (hindex _ _ _).trans_le (by omega)
  · refine ⟨S.t2Space_irreducibleModuliSpace _,
      S.secondCountableTopology_irreducibleModuliSpace _,
      A.exists_isSmoothModuliStructure η.isSmooth η.isSelfDual ?_ hη⟩
    exact (hindex _ _ _).trans (by rw [Int.toNat_of_nonneg hpos])

end Manifold.SpincStructureFour
