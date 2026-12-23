/-
Conjugation by the R-matrix on the tensor square of the quantum torus of the punctured disc.
-/
import Canon.Lemmas.FurtherTheory.ClusterRealisation.CartanConjugation
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanExtensionInjective
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRProduct

/-!
# The map `Ad_R`

Conjugation by the universal R-matrix `R = R̄ 𝒦` of `U_q(sl_(n+1))` on `D_n ⊗ D_n`, formed in the
extension in which `R` lives.  Its values are series: conjugation by the Cartan factor `𝒦` is an
automorphism of `D_n ⊗ D_n`, and the quasi R-matrix `R̄` is a unit of the completion.

## Main definitions

* `FurtherTheory.ClusterRealisation.adRMatrix`: the map `Ad_R`.
-/

namespace FurtherTheory.ClusterRealisation

open QuantumGroup.ClusterRealisation

variable {n : ℕ} {k : Type*} [Field k] (v : kˣ)

/-- The universal R-matrix is invertible. -/
theorem isUnit_universalRImage (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    IsUnit (universalRImage (n := n) v) :=
  ((isUnit_quasiRMatrix_image (isGeneric_sq hv)).map (ofCompletion v)).mul (Units.isUnit _)

/-- The universal R-matrix as a unit of the extension by the Cartan factor. -/
noncomputable def universalRUnit (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    (CartanExtension k v n)ˣ where
  val := universalRImage v
  inv := Ring.inverse (universalRImage v)
  val_inv := Ring.mul_inverse_cancel _ (isUnit_universalRImage v hv)
  inv_val := Ring.inverse_mul_cancel _ (isUnit_universalRImage v hv)

/-- Conjugation by the universal R-matrix takes `D_n ⊗ D_n` to its completion. -/
theorem conj_universalRUnit_mem (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (x : DoubleTorus k v n) :
    ConjAct.toConjAct (universalRUnit (n := n) v hv) • ofCompletion v (toCompletion v x) ∈
      (ofCompletion v).range := by
  have hR := isUnit_quasiRMatrix_image (n := n) (isGeneric_sq hv)
  refine ⟨quasiRMatrix v * toCompletion v (adCartan v x) * Ring.inverse (quasiRMatrix v), ?_⟩
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.eq_mul_inv_iff_mul_eq]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, universalRUnit, universalRImage]
  rw [mul_assoc _ (cartanFactor v).val, cartanFactor_mul_ofCompletion, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, Ring.inverse_mul_cancel_right _ _ hR]

/-- Conjugation `Ad_R` by the universal R-matrix `R = R̄ 𝒦` on `D_n ⊗ D_n`: the map of algebras
`x ↦ R x R⁻¹`, formed in the extension by the Cartan factor, where its values lie in the completion
of `D_n ⊗ D_n`.

See more: schrader-shapiro-cluster-realization-u p.22; schrader-shapiro-cluster-realization-u p.21
Convention: `v = q^(1/2)` is no root of unity, so that `R̄` is a unit of the completion; conjugation by `R̄` takes `D_n ⊗ D_n` into this completion and not into itself, and no extension of `Ad_𝒦` to all series is claimed; `Ad_R` is conjugation by `R` itself, the composite `Ad_R̄ ∘ Ad_𝒦` of the two maps of p.21. -/
noncomputable def adRMatrix (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    DoubleTorus k v n →ₐ[k] Completion k v n :=
  (AlgEquiv.ofInjective (ofCompletion v) (ofCompletion_injective v n)).symm.toAlgHom.comp
    (((MulSemiringAction.toAlgHom k _ (ConjAct.toConjAct (universalRUnit (n := n) v hv))).comp
      ((ofCompletion v).comp (toCompletion v))).codRestrict _ (conj_universalRUnit_mem v hv))

end FurtherTheory.ClusterRealisation
