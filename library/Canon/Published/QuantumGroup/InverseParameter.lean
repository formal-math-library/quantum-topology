import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The quantum groups at inverse parameters

The quantum groups `U_q(𝔤)` and `U_{q⁻¹}(𝔤)` are isomorphic algebras. The isomorphism keeps the
generators `E_i` and `F_i` and inverts the `K_μ`. Followed by the Chevalley involution of `U_q(𝔤)`
it exchanges the `E_i` with the `F_i` and keeps the `K_μ`.

## Main definitions

* `Published.QuantumGroup.invParameterMap`: the algebra map `U_{q⁻¹} → U_q` with `E_i ↦ E_i`,
  `F_i ↦ F_i` and `K_μ ↦ K_{-μ}`.
* `Published.QuantumGroup.invParameterSwap`: the algebra map `U_{q⁻¹} → U_q` with `E_i ↦ F_i`,
  `F_i ↦ E_i` and `K_μ ↦ K_μ`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (k : Type*) [Field k] (q : kˣ)
  (R : LatticeDatum C Λ)

/-- The algebra map from the quantum group at the parameter `q⁻¹` to the quantum group at the
parameter `q` that sends `E_i` to `E_i`, `F_i` to `F_i` and `K_μ` to `K_{-μ}`. It is an isomorphism.

See more: standard textbooks -/
noncomputable def invParameterMap : Uq k q⁻¹ R →ₐ[k] Uq k q R :=
  Uq.lift (Uq.E k q R) (Uq.F k q R) (fun μ => Uq.K k q R (-μ))
    (by rw [neg_zero, Uq.K_zero])
    (fun μ ν => by rw [Uq.K_mul_K, neg_add])
    (fun μ i => by rw [Uq.K_mul_E, map_neg, inv_zpow'])
    (fun μ i => by rw [Uq.K_mul_F, map_neg, inv_zpow'])
    (fun i => by
      rw [Uq.E_mul_F_sub, neg_neg, inv_pow, inv_inv, ← neg_sub (Uq.K k q R (R.root i)), smul_neg,
        ← neg_smul, ← inv_neg, neg_sub])
    (fun _ _ hij => Uq.E_mul_F_comm hij)
    (fun _ _ hij => by
      simpa only [qSerre, inv_pow, qBinomial_inv] using Uq.qSerre_E (k := k) (q := q) (R := R) hij)
    (fun _ _ hij => by
      simpa only [qSerre, inv_pow, qBinomial_inv] using Uq.qSerre_F (k := k) (q := q) (R := R) hij)

/-- The algebra map from the quantum group at the parameter `q⁻¹` to the quantum group at the
parameter `q` that sends `E_i` to `F_i`, `F_i` to `E_i` and `K_μ` to `K_μ`. It is an isomorphism.

See more: standard textbooks -/
noncomputable def invParameterSwap : Uq k q⁻¹ R →ₐ[k] Uq k q R :=
  Uq.lift (Uq.F k q R) (Uq.E k q R) (Uq.K k q R) Uq.K_zero Uq.K_mul_K
    (fun μ i => by rw [Uq.K_mul_F, inv_zpow'])
    (fun μ i => by rw [Uq.K_mul_E, inv_zpow', neg_neg])
    (fun i => by
      rw [← neg_sub (Uq.E k q R i * Uq.F k q R i), Uq.E_mul_F_sub, inv_pow, inv_inv, ← neg_smul,
        ← inv_neg, neg_sub])
    (fun _ _ hij => (Uq.E_mul_F_comm hij.symm).symm)
    (fun _ _ hij => by
      simpa only [qSerre, inv_pow, qBinomial_inv] using Uq.qSerre_F (k := k) (q := q) (R := R) hij)
    (fun _ _ hij => by
      simpa only [qSerre, inv_pow, qBinomial_inv] using Uq.qSerre_E (k := k) (q := q) (R := R) hij)

end Published.QuantumGroup
