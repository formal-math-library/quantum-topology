/-
The SO(3) quantum representations at prime level have dense image: proof.
-/
import Canon.LinearAlgebra.ProjectiveUnitaryGroup
import Canon.Bridge.Proofs.BHMV.SplittingExistence
import Canon.Bridge.Proofs.WRT.SO3Density.Positive
import Canon.Bridge.Proofs.WRT.SO3Form.Root
import Canon.Bridge.Proofs.WRT.SO3Implementers.Representation
import Canon.Bridge.Proofs.WRT.SO3Form.Transfer
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.CylinderRepresentation
import Canon.WRT.LarsenWang.Statements

/-!
# Density of the SO(3) quantum representations: proof

## Main results

* `WRT.denseRange_so3QuantumRepresentation_proved`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Skein

namespace WRT

-- The further imports offer second instances for the smooth line; keep those of the statements.
attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

/-- **Density of the SO(3) quantum representations**; proved.

Route: the representation, which the source takes from Turaev's book, is
`FurtherNotions.QuantumAction.existsUnique_isBHMVRepresentation`.  For unitarity, at the root with loop
value `2 cos (π / r)` the paths of even colours carry a positive form in which the curves of a
standard Humphries system are self-adjoint; these curves generate the skein algebra, so it gives
the form of every splitting (`WRT.exists_standardForm`, `WRT.exists_positive_form_of_standard`).
For any form the implementers give unitaries, and the closure of the image contains the twists,
polynomials in the curve operators (`WRT.HeegaardSplitting.exists_denseRange_of_form`).

Departures: in place of the classification of compact groups and of their small representations
used in the source there is linear algebra
(`WRT.LarsenWang.forall_unitary_mem_of_humphries_seven`): two curves crossing once act by Jacobi
blocks, a block of length two gives a copy of `su(2)` in the Lie algebra of the closure, a colour
without a partner splits this Lie algebra into off-diagonal parts, and the connected pattern of the
system makes it all of `sl(n)`.  At `r = 5` the copy of `su(2)` comes from three curves in a chain,
by a rotation of infinite order (`WRT.LarsenWang.forall_unitary_mem_of_humphries_five`).  The source
also cites the irreducibility of the representations (Roberts), the tensor decomposition of the
theories, the dimension formula, the image in genus one and the earlier proof for `r = 5`.  None of
these is used: in place of irreducibility stands that the skein algebra acts by all endomorphisms
(`WRT.HeegaardSplitting.exists_surjective_algHom_skeinOperator`). -/
theorem denseRange_so3QuantumRepresentation_proved {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) {g : ℕ}
    (hg : 2 ≤ g) :
    (∃ A : ℂˣ, IsPrimitiveRoot A (2 * r) ∧
      ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g)
        (s : HeegaardSplitting Sg.orientation g),
        ∃ B, IsBHMVHermitianForm s r A B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re) ∧
    ∀ (A : ℂˣ), IsPrimitiveRoot A (2 * r) →
      ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g),
        Nonempty (HeegaardSplitting Sg.orientation g) ∧
        ∀ (s : HeegaardSplitting Sg.orientation g) B, IsBHMVHermitianForm s r A B →
          (∀ v, v ≠ 0 → 0 < (B v v).re) →
          Module.Finite ℂ (BHMVSpace s ℂ A) ∧
          (∃! ρ, FurtherNotions.IsBHMVRepresentation s r A ρ) ∧
          ∀ ρ, FurtherNotions.IsBHMVRepresentation s r A ρ →
          ∀ (n : ℕ) (b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A)),
            (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
            ∃ ρU : Surface.Mod Sg.orientation (∅ : Set S) →*
                Matrix.ProjectiveUnitaryGroup (Fin n),
              (∀ φ (U : Matrix.unitaryGroup (Fin n) ℂ),
                (∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, QuotientGroup.mk T = ρ φ ∧
                    LinearMap.toMatrix b b T.toLinearMap = U) ↔
                  (QuotientGroup.mk U : Matrix.ProjectiveUnitaryGroup (Fin n)) = ρU φ) ∧
              DenseRange ρU := by
  obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := hr.odd_of_ne_two (by omega)
  have hm : 1 ≤ m := by omega
  refine ⟨?_, fun A hA S _ _ _ _ Sg => ?_⟩
  · obtain ⟨A, hA, hδ⟩ := exists_root_cos hm
    exact ⟨A, IsPrimitiveRoot.coe_units_iff.1 hA, fun S _ _ _ _ Sg s =>
      exists_positive_form (by omega) (by omega) hA hδ Sg s⟩
  have : CompactSpace S := Sg.isOfType.compactSpace
  refine ⟨?_, fun s B hB _ => ⟨s.finite_bhmvSpace (by omega) (IsPrimitiveRoot.coe_units_iff.2 hA),
    FurtherNotions.QuantumAction.existsUnique_isBHMVRepresentation s (by omega)
      (odd_two_mul_add_one m) hA, fun R hR n b hb => ?_⟩⟩
  swap
  · obtain ⟨ρ, hρ, hsurj⟩ :=
      s.exists_surjective_algHom_skeinOperator (by omega) (IsPrimitiveRoot.coe_units_iff.2 hA)
    obtain ⟨ρU, hρU, hd⟩ := s.exists_denseRange_of_form hr h5 hg hA Sg hB hb
    refine ⟨ρU, fun φ U => ?_, hd⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact (exists_congr fun T => and_congr_left' (s.mk_eq_apply_iff hρ hsurj
      ((FurtherNotions.QuantumAction.isBHMVRepresentation_iff_isQuantumRepresentation s
        (by omega) (odd_two_mul_add_one m)).1 hR) f T)).trans (hρU f U)
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  obtain ⟨e, he⟩ :=
    Canon.QuantumRep.exists_diffeomorph_standardSurface_of_isSurfaceOfType T.orientation hT
  refine HeegaardSplitting.nonempty_of_diffeomorph_standardSurface Sg.orientation (Φ.trans e) ?_
  refine he.comp ?_ (e.mdifferentiable (by simp)) (Φ.mdifferentiable (by simp))
  rw [← Manifold.Orientation.toOther_ofOther T.orientation]
  exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hΦ

end WRT

end
