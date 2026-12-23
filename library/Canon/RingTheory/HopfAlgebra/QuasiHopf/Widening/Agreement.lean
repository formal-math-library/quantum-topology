import Canon.RingTheory.HopfAlgebra.QuasiHopf

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map)

namespace QuasiBialgebraStruct

variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H]

/-- The printed notion against the pair: a `k`-algebra `H` with unital algebra maps
`Δ : H → H ⊗ H`, `ε : H → k` and an invertible `Φ ∈ H^{⊗3}` is a quasi-bialgebra in the printed
sense (the identities (5.21)–(5.24) of Proposition 5.12.4) exactly when the data
`QuasiBialgebraStruct.mk Δ ε Φ` satisfy `QuasiBialgebraStruct.IsQuasiBialgebra`. On the right the
identities are written as printed, `H^{⊗3} = H ⊗ (H ⊗ H)` and `H^{⊗4} = H ⊗ (H ⊗ (H ⊗ H))`;
in (5.23) and (5.24) the factor `k` is kept, so that `h` is read as `1 ⊗ h` in `k ⊗ H` and as
`h ⊗ 1` in `H ⊗ k`, and `1 ⊗ 1` as `1 ⊗ (1 ⊗ 1)` in `H ⊗ (k ⊗ H)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.12.5 with the identities
(5.21)–(5.24) of Proposition 5.12.4, p. 111. -/
theorem isQuasiBialgebra_mk_iff_printed (Δ : H →ₐ[k] H ⊗[k] H) (ε : H →ₐ[k] k)
    (Φ : (H ⊗[k] (H ⊗[k] H))ˣ) :
    (QuasiBialgebraStruct.mk Δ ε Φ).IsQuasiBialgebra ↔
      (∀ h : H, map (.id k H) Δ (Δ h) =
        Φ.val * Algebra.TensorProduct.assoc k k k H H H (map Δ (.id k H) (Δ h)) * Φ⁻¹.val) ∧
      map (.id k H) (map (.id k H) Δ) Φ.val *
          Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H) (map Δ (.id k (H ⊗[k] H)) Φ.val) =
        ((1 : H) ⊗ₜ[k] Φ.val) *
          map (.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
            (map (.id k H) (map Δ (.id k H)) Φ.val) *
          map (.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
            (Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H (Φ.val ⊗ₜ[k] (1 : H))) ∧
      (∀ h : H, map ε (.id k H) (Δ h) = (1 : k) ⊗ₜ[k] h ∧
        map (.id k H) ε (Δ h) = h ⊗ₜ[k] (1 : k)) ∧
      map (.id k H) (map ε (.id k H)) Φ.val = (1 : H) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : H)) := by
  have hc : map (.id k H) ((Algebra.TensorProduct.lid k H).toAlgHom.comp (map ε (.id k H))) =
      (map (.id k H) (Algebra.TensorProduct.lid k H).toAlgHom).comp
        (map (.id k H) (map ε (.id k H))) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have hinj : Function.Injective (map (.id k H) (Algebra.TensorProduct.lid k H).toAlgHom) := by
    have he : ⇑(map (.id k H) (Algebra.TensorProduct.lid k H).toAlgHom) =
        ⇑(Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.lid k H)) := rfl
    rw [he]
    exact AlgEquiv.injective _
  have h1 : map (.id k H) (Algebra.TensorProduct.lid k H).toAlgHom
      ((1 : H) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : H))) = 1 := by
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (1 : H) ⊗ₜ[k] Algebra.TensorProduct.lid k H ((1 : k) ⊗ₜ[k] (1 : H)) = 1
    rw [Algebra.TensorProduct.lid_tmul, one_smul, Algebra.TensorProduct.one_def]
  constructor
  · rintro ⟨hcc, hp, hl, hr, ha⟩
    refine ⟨hcc, hp, fun h => ⟨?_, ?_⟩, ?_⟩
    · apply (Algebra.TensorProduct.lid k H).injective
      rw [Algebra.TensorProduct.lid_tmul, one_smul]
      exact hl h
    · apply (Algebra.TensorProduct.rid k k H).injective
      rw [Algebra.TensorProduct.rid_tmul, one_smul]
      exact hr h
    · apply hinj
      rw [h1, ← AlgHom.comp_apply, ← hc]
      exact ha
  · rintro ⟨hcc, hp, hu, ha⟩
    refine ⟨hcc, hp, fun h => ?_, fun h => ?_, ?_⟩
    · change Algebra.TensorProduct.lid k H (map ε (.id k H) (Δ h)) = h
      rw [(hu h).1, Algebra.TensorProduct.lid_tmul, one_smul]
    · change Algebra.TensorProduct.rid k k H (map (.id k H) ε (Δ h)) = h
      rw [(hu h).2, Algebra.TensorProduct.rid_tmul, one_smul]
    · change map (.id k H) ((Algebra.TensorProduct.lid k H).toAlgHom.comp (map ε (.id k H)))
        Φ.val = 1
      rw [hc, AlgHom.comp_apply, ha, h1]

end QuasiBialgebraStruct

end
