import Canon.Other.Proofs.Lemmas.Manifold.Casson.ConnectedSumAdditivity
import Canon.Other.Proofs.Lemmas.Manifold.Casson.RokhlinParity
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ResidueValue
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkOfSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold
import Canon.Other.Proofs.Manifold.Casson.Basic
import Canon.Other.Proofs.Manifold.ConnectedSum.Smooth
import Canon.Other.Proofs.Manifold.Rokhlin.SpinBordism

/-!
# Additivity of the Casson invariant and its reduction modulo two: proof
-/

noncomputable section

open scoped Manifold

namespace Canon

open SpatialFramedLink

/-- A function with Casson's axioms is additive under connected sum, and the signature of every
spin filling of a homology sphere is eight times its value modulo sixteen.

Route: additivity is that of the first-order coefficient of the unified invariant
(`IsCassonInvariant.apply_connectedSum`), sums exist by
`exists_orientedHomologySphere_connectedSum`. The sphere is surgery on an even unimodular link
(`exists_isRokhlinInvariant`), whose empty sublink carries the spin structure, so every spin
filling has the signature of the linking matrix modulo sixteen (`exists_hasSignature_residue`),
fillings exist (`exists_spinFilling`), and an eighth of the signature is the invariant modulo two
(`IsCassonInvariant.intCast_eq_rokhlin`). Departures from the usual proof: Rokhlin's theorem is
not quoted, and values of the unified invariant at roots of order two and four replace the
comparison of the Arf invariant with the Alexander polynomial along surgeries. -/
theorem cassonInvariant_additive_rokhlin_proved (lam : OrientedHomologySphere → ℤ)
    (hlam : IsCassonInvariant lam) :
    (∀ M N : OrientedHomologySphere,
      (∃ S : OrientedHomologySphere,
        IsOrientedConnectedSum M.orientation N.orientation S.orientation) ∧
        ∀ S : OrientedHomologySphere,
          IsOrientedConnectedSum M.orientation N.orientation S.orientation →
            lam S = lam M + lam N) ∧
    ∀ M : OrientedHomologySphere,
      (∃ (σ : ManifoldSpinStructure M.orientation 3) (μ : ZMod 16), IsRokhlinSpinInvariant σ μ) ∧
        ∀ (σ : ManifoldSpinStructure M.orientation 3) (μ : ZMod 16),
          IsRokhlinSpinInvariant σ μ → μ = 8 * (lam M : ZMod 16) := by
  refine ⟨fun M N => ⟨exists_orientedHomologySphere_connectedSum M N,
    fun S hS => hlam.apply_connectedSum hS⟩, fun M => ?_⟩
  have := M.isIntegralHomologySphere.connectedSpace
  obtain ⟨ρ, hρ⟩ := ClosedOrientedManifold.exists_isRokhlinInvariant
    (M := M.toClosedOrientedManifold) M.isIntegralHomologySphere
  have hlamρ := hlam.intCast_eq_rokhlin hρ
  obtain ⟨F, ⟨τ, ψ, σ', hτ, hg⟩, ⟨-, heven⟩, ⟨-, hdet⟩, k, hk, hρk⟩ := hρ
  have hchar : IsCharacteristicSet F.linkingMatrix ∅ := (isCharacteristicSet_empty_iff _).2 heven
  have hev : ∀ i, Even (F.framingNumber i) := fun i => by
    simpa [SpatialFramedLink.linkingMatrix] using heven i
  have hodd : Odd F.linkingMatrix.det := by
    rcases Int.isUnit_iff.1 hdet with h | h <;> simp [h]
  have key : ∀ (s : ManifoldSpinStructure M.orientation 3)
      (W : Bordism M.toClosedOrientedManifold (ClosedOrientedManifold.empty 3))
      (t : ManifoldSpinStructure W.orientation 4), W.IsSpinExtension t s →
      ∃ j : ℤ, HasSignature W.orientation j ∧ (j : ZMod 16) = 8 * (lam M : ZMod 16) := by
    intro s W t ht
    obtain ⟨C, hC, hp⟩ := exists_sublink hτ hg s
    obtain rfl : C = ∅ := IsCharacteristicSet.eq_of_odd_det hodd hC hchar
    obtain ⟨j, hj, hjm⟩ := Bordism.exists_hasSignature_residue ht ⟨τ, ψ, σ', hτ, hg, hp⟩
      (hasRokhlinResidue_empty_of_even hev)
    refine ⟨j, hj, ?_⟩
    obtain ⟨d, hd⟩ : (2 : ℤ) ∣ k - lam M :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (hρk.symm.trans hlamρ.symm).symm
    rw [hjm, hk, show k = lam M + 2 * d by omega]
    push_cast
    rw [mul_add, ← mul_assoc, show (8 * 2 : ZMod 16) = 0 from rfl, zero_mul, add_zero]
  constructor
  · obtain ⟨s, -⟩ := exists_spin_of_isCharacteristicSet hτ hg hchar
    obtain ⟨W, -, t, ht⟩ :=
      M.toClosedOrientedManifold.exists_spinFilling s
    obtain ⟨j, hj, -⟩ := key s W t ht
    exact ⟨s, _, W, t, j, ht, hj, rfl⟩
  · rintro s μ ⟨W, t, i, ht, hi, rfl⟩
    obtain ⟨j, hj, hj'⟩ := key s W t ht
    rw [W.hasSignature_unique hi hj, hj']

end Canon

end
