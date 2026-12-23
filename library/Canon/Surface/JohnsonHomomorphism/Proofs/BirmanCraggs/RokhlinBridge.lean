/-
The Rokhlin invariant of an even surgery presentation in the sense of spin fillings.
-/
import Canon.Bridge.Proofs.Spin.Filling
import Canon.Other.Proofs.Manifold.Casson.Rokhlin.Proofs
import Canon.Other.Proofs.Manifold.Rokhlin

/-!
# The Rokhlin invariant from an even presentation

A homology sphere which is surgery on a link with even unimodular linking matrix bounds a spin
4-manifold, and every such filling has the signature of that matrix modulo sixteen. So an eighth
of the signature of the matrix is its Rokhlin invariant modulo two.

## Main results

* `StableMappingClass.isRokhlinInvariantMod2_of_isRokhlinInvariant`
-/

open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Canon Canon.SpatialFramedLink

/-- The invariant of an even presentation is the Rokhlin invariant modulo two. -/
theorem isRokhlinInvariantMod2_of_isRokhlinInvariant {M : ClosedOrientedManifold 3}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) {μ : ZMod 2}
    (h : IsRokhlinInvariant M.orientation μ) :
    Manifold3.IsRokhlinInvariantMod2 (_root_.Manifold.Orientation.ofOther M.orientation) μ := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨F, ⟨τ, ψ, σ', hτ, hg⟩, ⟨-, heven⟩, -, k, hk, rfl⟩ := h
  have hchar : IsCharacteristicSet F.linkingMatrix ∅ := (isCharacteristicSet_empty_iff _).2 heven
  have hev : ∀ i, Even (F.framingNumber i) := fun i => by
    simpa [SpatialFramedLink.linkingMatrix] using heven i
  obtain ⟨s, hp⟩ := exists_spin_of_isCharacteristicSet hτ hg hchar
  obtain ⟨B, hB, t, ht⟩ := M.exists_spinFilling s
  obtain ⟨j, hj, hjm⟩ := Bordism.exists_hasSignature_residue ht ⟨τ, ψ, σ', hτ, hg, hp⟩
    (hasRokhlinResidue_empty_of_even hev)
  rw [hk, ZMod.intCast_eq_intCast_iff_dvd_sub] at hjm
  obtain ⟨l, rfl⟩ : (8 : ℤ) ∣ j := by push_cast at hjm ⊢; omega
  have e : ((l : ℤ) : ZMod 2) = (k : ZMod 2) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast at hjm ⊢
    omega
  obtain ⟨W, _, _, _, oW, D, hD⟩ := B.exists_copy
  exact e ▸ Bordism.isRokhlinInvariantMod2_of_isSpinExtension hD hM ht hj

end StableMappingClass
