import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CouponSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Assoc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.LeftUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Cylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.PairLaws
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.UnitCut

/-!
# The identity of the sphere of the unit cut into a test and a ball

The identity cylinder of `Ŝ₀` is cut along its middle sphere into two coupons on a pair of
strands coloured by `V₀`. So the laws of the invariants of sums and self-sums along such a sphere
make it act as a non-zero multiple of one test followed by any ball of the unit.

## Main results

* `Canon.IsStatePairing.exists_test_cut_gradingSphere_zero`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- **The cut of the sphere of the unit.** One test, followed by any ball of the unit, acts as a
non-zero multiple of the identity of `Ŝ₀`. -/
theorem IsStatePairing.exists_test_cut_gradingSphere_zero (hr : ¬ 4 ∣ r)
    (hP : IsStatePairing P) :
    ∃ Bd : DecoratedCobordism (gradingSphere r 0) (empty r),
      ∀ {Bu : DecoratedCobordism (empty r) (gradingSphere r 0)}, Bu.IsUnitBall →
        ∃ (N : DecoratedCobordism (gradingSphere r 0) (gradingSphere r 0)) (c : ℂ), c ≠ 0 ∧
          IsComposite Bd Bu N ∧ ActsAs P c (gradingSphere r 0).identityCylinder N := by
  obtain ⟨f, g, u, hu, hsum, hself⟩ := SphereRow.exists_pair_laws (r := r)
  have hI := ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr
  obtain ⟨L, hL⟩ := (SphereRow.pair r).exists_isRayShift
  obtain ⟨A, B, N, φ₁, φ₂, e, h, hN, hNo, hNi, -, -⟩ :=
    SphereRow.exists_isSphereCut_identityCylinder (R := SphereRow.pair r) hL
      ⟨_, List.mem_cons_self, projective_of_iso_typical (Or.inr ⟨0, by simp⟩)
        (CategoryTheory.Iso.refl _)⟩ f g
  exact ⟨_, fun {Bu} hBu ↦ exists_cut_gradingSphere_zero (fun M N ↦ exists_isComposite M N)
    (fun _ _ _ _ h h' ↦ IsComposite.isDiffeomorphic h h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦ IsComposite.isDiffeomorphic_assoc
      (fun h h' ↦ IsComposite.isDiffeomorphic h h') h₁ h₂ h₃ h₄)
    (fun M ↦ isComposite_identityCylinder_left M) hP
    (existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant hr) hI) hI hr hBu
    (h.exists_actsAs_composite hr hP hsum hself hN hNo hNi hu)⟩

end Canon

end
