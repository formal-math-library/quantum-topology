/-
Invariance of the values of the LMO invariant on rational homology spheres.
-/
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.LMO.Omega
import Canon.LMO.NormalizedInvariant

/-!
# The LMO invariant of rational homology spheres

The values of both normalisations of the invariant agree on manifolds related by an
orientation-preserving homeomorphism.

* `LMO.IsValue.eq_of_homeomorphPreserves`
* `LMO.IsNormalizedValue.eq_of_homeomorphPreserves`
-/

open scoped Manifold ContDiff

noncomputable section

namespace LMO

open Jacobi

variable {M M' : BordismB.ClosedOrientedManifold 3}

/-- Values on manifolds related by an orientation-preserving homeomorphism are equal. -/
theorem IsValue.eq_of_homeomorphPreserves {f : M.carrier ≃ₜ M'.carrier}
    (hf : M.orientation.HomeomorphPreserves M'.orientation f) {z z' : Space.Completed ℂ}
    (hz : IsValue M z) (hz' : IsValue M' z') : z = z' := by
  obtain ⟨k, L, hL, hM, rfl⟩ := hz
  obtain ⟨k', L', hL', hM', rfl⟩ := hz'
  refine Subtype.ext (PowerSeries.ext fun n => ?_)
  simp only [omegaSeries, PowerSeries.coeff_mk]
  split_ifs
  · rfl
  · rw [omega_eq_of_isSurgery n (isIotaValue_iotaClass_modifiedIntegral n) hL hL' hM hM' hf]

/-- Normalised values on rational homology spheres related by an orientation-preserving
homeomorphism are equal. -/
theorem IsNormalizedValue.eq_of_homeomorphPreserves {f : M.carrier ≃ₜ M'.carrier}
    (hf : M.orientation.HomeomorphPreserves M'.orientation f) {z z' : Space.Completed ℂ}
    (hz : IsNormalizedValue M z) (hz' : IsNormalizedValue M' z') : z = z' := by
  obtain ⟨hM, w, hw, e⟩ := hz
  obtain ⟨-, w', hw', e'⟩ := hz'
  obtain rfl := hw.eq_of_homeomorphPreserves hf hw'
  have := hM.2.2.2.2.2
  have hord : Manifold3.firstHomologyOrder M.carrier = Manifold3.firstHomologyOrder M'.carrier :=
    Nat.card_congr ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of M.carrier)
        (Y := TopCat.of M'.carrier) f)).toLinearEquiv.toEquiv)
  have hne : (Manifold3.firstHomologyOrder M.carrier : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  have e'' := e' d
  rw [← hord] at e''
  exact smul_right_injective _ (pow_ne_zero d hne) ((e d).symm.trans e'')

end LMO

end
